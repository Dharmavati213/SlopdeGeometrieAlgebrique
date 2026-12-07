/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.LinearGroup.ClosedUnipotentOrbits
import SGA.Foundations.LinearGroup.TorusNormalizer

/-!
# The points of a closed orbit that are fixed by a torus

Let `Γ` be a closed irreducible group of matrices over an algebraically closed field, `T` a maximal torus of `Γ`, and `Z` a closed orbit of `Γ` in the projective space of a rational
representation (as a set of vectors).

* `Subgroup.OrbitData Γ`: these data.
* `Subgroup.OrbitData.exists_norm`: any two points of `Z` that are fixed by `T` are conjugate under the normalizer of `T`.
* `Subgroup.OrbitData.exists_top`: there is a point `y` that is fixed by `T`, and a coordinate `i₀`, such that the points `x` of `Z` with `x i₀ ≠ 0` are the points `l y`, where `l` is
  the identity plus a part that lowers weights.
* `Subgroup.OrbitData.exists_centralizer`: let `S` be a torus in `T`. If `x i₀ ≠ 0`, and if `S` acts on `x` and `y` by the same character, then `x` is a multiple of `c y`, where `c` is
  in the centralizer of `S`.

So the orbits of the centralizer of `S` on the set of the fixed points of `S` are open. The proof of the last statement: go to the limit with the one-parameter subgroup that was used for
`i₀`, until `l` is in the big cell of a one-parameter subgroup of `S`.
-/

open MvPolynomial Matrix

universe u

namespace Subgroup

variable {k : Type u} [Field k] {n : Type} [Fintype n] [DecidableEq n]

/-- The matrix of a basis of eigenvectors of a torus. -/
lemma exists_basisMatrix {r : ℕ} {τ : (Fin r → kˣ) →* GL n k} (hτ : IsTorusHom τ) :
    ∃ (P : GL n k) (χ : n → Fin r → ℤ), ∀ t, ((P⁻¹ * τ t * P : GL n k) : Matrix n n k) = diagonal fun i ↦ (torusWeight t (χ i) : k) := by
  obtain ⟨b, χ, hb⟩ := hτ
  let e : (n → k) ≃ₗ[k] (n → k) := b.equivFun.symm
  let P : GL n k :=
    { val := LinearMap.toMatrix' (e : (n → k) →ₗ[k] (n → k))
      inv := LinearMap.toMatrix' (e.symm : (n → k) →ₗ[k] (n → k))
      val_inv := by rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self, LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]
      inv_val := by rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm, LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id] }
  have hP (i : n) : (P : Matrix n n k) *ᵥ Pi.single i 1 = b i := by
    change LinearMap.toMatrix' (e : (n → k) →ₗ[k] (n → k)) *ᵥ _ = _
    rw [LinearMap.toMatrix'_mulVec]
    change b.equivFun.symm _ = _
    rw [LinearEquiv.symm_apply_eq]
    funext j
    rw [Module.Basis.equivFun_apply, Module.Basis.repr_self, Finsupp.single_apply, Pi.single_apply]
    exact if_congr eq_comm rfl rfl
  have hPinv (i : n) : ((P⁻¹ : GL n k) : Matrix n n k) *ᵥ b i = Pi.single i 1 := by
    rw [← hP i, mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]
  refine ⟨P, χ, fun t ↦ Matrix.ext_of_mulVec_single fun i ↦ ?_⟩
  rw [Units.val_mul, Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec, hP, hb, mulVec_smul, hPinv, diagonal_mulVec_single, mul_one]
  ext j
  by_cases hj : j = i
  · subst hj
    simp
  · simp [Pi.single_eq_of_ne hj]

/-- One-parameter subgroups of a torus. -/
lemma isOneParameter_of_torus {r : ℕ} {τ : (Fin r → kˣ) →* GL n k} {P : GL n k} {χ : n → Fin r → ℤ}
    (h : ∀ t, ((P⁻¹ * τ t * P : GL n k) : Matrix n n k) = diagonal fun i ↦ (torusWeight t (χ i) : k)) (e : Fin r → ℤ) :
    IsOneParameter P (fun i ↦ ∑ c, χ i c * e c) fun s ↦ τ fun c ↦ s ^ e c := fun s ↦ by
  rw [h]
  congr 1
  funext i
  rw [torusWeight_zpow]

/-- A matrix that only has entries between equal weights commutes with the torus. -/
lemma commute_of_diagonal {r : ℕ} {τ : (Fin r → kˣ) →* GL n k} {P : GL n k} {χ : n → Fin r → ℤ}
    (h : ∀ t, ((P⁻¹ * τ t * P : GL n k) : Matrix n n k) = diagonal fun i ↦ (torusWeight t (χ i) : k)) {γ : GL n k}
    (hγ : ∀ i j, χ i ≠ χ j → ((P⁻¹ * γ * P : GL n k) : Matrix n n k) i j = 0) (t : Fin r → kˣ) : Commute γ (τ t) := by
  have h1 : (P⁻¹ * γ * P) * (P⁻¹ * τ t * P) = (P⁻¹ * τ t * P) * (P⁻¹ * γ * P) := by
    have h0 : ((P⁻¹ * γ * P : GL n k) : Matrix n n k) * diagonal (fun i ↦ (torusWeight t (χ i) : k)) =
        diagonal (fun i ↦ (torusWeight t (χ i) : k)) * ((P⁻¹ * γ * P : GL n k) : Matrix n n k) := by
      ext i j
      rw [mul_diagonal, diagonal_mul]
      by_cases hij : χ i = χ j
      · rw [hij, mul_comm]
      · rw [hγ i j hij, zero_mul, mul_zero]
    rw [← h t, ← Units.val_mul, ← Units.val_mul] at h0
    exact Units.ext h0
  have h2 : P⁻¹ * (γ * τ t) * P = P⁻¹ * (τ t * γ) * P := by
    have h3 : P⁻¹ * (γ * τ t) * P = (P⁻¹ * γ * P) * (P⁻¹ * τ t * P) := by group
    have h4 : P⁻¹ * (τ t * γ) * P = (P⁻¹ * τ t * P) * (P⁻¹ * γ * P) := by group
    rw [h3, h4, h1]
  exact mul_left_cancel (mul_right_cancel h2)

/-- If the first standard vectors are eigenvectors, a torus acts on them by characters. -/
lemma exists_weights_of_diagonal {r m : ℕ} {τ : (Fin r → kˣ) →* GL (Fin m) k} (hτ : IsTorusHom τ) (hd : ∀ t, ∃ c : Fin m → k, (τ t : Matrix (Fin m) (Fin m) k) = diagonal c) :
    ∃ ψ : Fin m → Fin r → ℤ, ∀ t, (τ t : Matrix (Fin m) (Fin m) k) = diagonal fun i ↦ (torusWeight t (ψ i) : k) := by
  obtain ⟨b, χ, hb⟩ := hτ
  have key (i : Fin m) : ∃ d : Fin r → ℤ, ∀ t, (τ t : Matrix (Fin m) (Fin m) k) *ᵥ Pi.single i 1 = (torusWeight t d : k) • (Pi.single i 1 : Fin m → k) := by
    obtain ⟨j, hj⟩ : ∃ j, b.repr (Pi.single i 1) j ≠ 0 := by
      by_contra hall
      push Not at hall
      have h1 : b.repr (Pi.single i 1 : Fin m → k) = 0 := Finsupp.ext hall
      rw [LinearEquiv.map_eq_zero_iff, Pi.single_eq_zero_iff] at h1
      exact one_ne_zero h1
    refine ⟨χ j, fun t ↦ ?_⟩
    obtain ⟨c, hc⟩ := hd t
    have h1 : (τ t : Matrix (Fin m) (Fin m) k) *ᵥ Pi.single i 1 = c i • (Pi.single i 1 : Fin m → k) := by
      rw [hc, diagonal_mulVec_single, mul_one, ← Pi.single_smul, smul_eq_mul, mul_one]
    have h2 : b.repr ((τ t : Matrix (Fin m) (Fin m) k) *ᵥ Pi.single i 1) j = (torusWeight t (χ j) : k) * b.repr (Pi.single i 1) j := by
      conv_lhs => rw [← b.sum_repr (Pi.single i 1), mulVec_sum]
      have h4 : ∑ l, (τ t : Matrix (Fin m) (Fin m) k) *ᵥ (b.repr (Pi.single i 1) l • b l) = ∑ l, ((torusWeight t (χ l) : k) * b.repr (Pi.single i 1) l) • b l :=
        Finset.sum_congr rfl fun l _ ↦ by rw [mulVec_smul, hb, smul_smul, mul_comm]
      rw [h4, b.repr_sum_self]
    rw [h1, map_smul, Finsupp.smul_apply, smul_eq_mul] at h2
    rw [h1, mul_right_cancel₀ hj h2]
  choose ψ hψ using key
  refine ⟨ψ, fun t ↦ Matrix.ext_of_mulVec_single fun i ↦ ?_⟩
  rw [hψ, diagonal_mulVec_single, mul_one, ← Pi.single_smul, smul_eq_mul, mul_one]

/-- A closed irreducible group with a maximal torus, and a closed orbit in the projective space of a rational representation. The torus is diagonal in the representation. -/
structure OrbitData (Γ : Subgroup (GL n k)) where
  isZariskiClosed : Γ.IsZariskiClosed
  isIrreducibleGroup : Γ.IsIrreducibleGroup
  /-- The dimension of the torus. -/
  r : ℕ
  /-- The torus. -/
  τ : (Fin r → kˣ) →* GL n k
  isTorusHom : IsTorusHom τ
  τ_mem : ∀ t, τ t ∈ Γ
  maximal : ∀ {r' : ℕ} (τ' : (Fin r' → kˣ) →* GL n k), IsTorusHom τ' → (∀ t, τ' t ∈ Γ) → (∀ t t', Commute (τ t) (τ' t')) → ∀ t', τ' t' ∈ Set.range τ
  /-- The dimension of the representation. -/
  m : ℕ
  /-- The representation. -/
  ρ : Γ →* GL (Fin m) k
  isRational : IsRational ρ
  /-- The weights of the torus in the representation. -/
  χ : Fin m → Fin r → ℤ
  ρ_τ : ∀ t, (ρ ⟨τ t, τ_mem t⟩ : Matrix (Fin m) (Fin m) k) = diagonal fun i ↦ (torusWeight t (χ i) : k)
  /-- The vectors of the closed orbit, and zero. -/
  Z : Set (Fin m → k)
  closed : MvPolynomial.IsZariskiClosed Z
  smul_mem : ∀ c : k, c ≠ 0 → ∀ z ∈ Z, c • z ∈ Z
  mulVec_mem : ∀ g : Γ, ∀ z ∈ Z, (ρ g : Matrix (Fin m) (Fin m) k) *ᵥ z ∈ Z
  exists_ne : ∃ z ∈ Z, z ≠ 0
  orbit : ∀ x ∈ Z, x ≠ 0 → ∀ y ∈ Z, y ≠ 0 → y ∈ repOrbit ρ x

namespace OrbitData

variable {Γ : Subgroup (GL n k)} (D : OrbitData Γ)

/-- The action on vectors. -/
def act (g : Γ) : (Fin D.m → k) →ₗ[k] (Fin D.m → k) := mulVecLin (D.ρ g : Matrix (Fin D.m) (Fin D.m) k)

lemma act_def (g : Γ) (z : Fin D.m → k) : D.act g z = (D.ρ g : Matrix (Fin D.m) (Fin D.m) k) *ᵥ z := rfl

lemma act_mul (g h : Γ) (z : Fin D.m → k) : D.act (g * h) z = D.act g (D.act h z) := by rw [act_def, act_def, act_def, map_mul, Units.val_mul, mulVec_mulVec]

lemma act_one (z : Fin D.m → k) : D.act 1 z = z := by rw [act_def, map_one, Units.val_one, one_mulVec]

lemma act_inv_act (g : Γ) (z : Fin D.m → k) : D.act g⁻¹ (D.act g z) = z := by rw [← act_mul, inv_mul_cancel, act_one]

lemma act_act_inv (g : Γ) (z : Fin D.m → k) : D.act g (D.act g⁻¹ z) = z := by rw [← act_mul, mul_inv_cancel, act_one]

lemma act_mem (g : Γ) {z : Fin D.m → k} (hz : z ∈ D.Z) : D.act g z ∈ D.Z := D.mulVec_mem g z hz

lemma act_ne_zero (g : Γ) {z : Fin D.m → k} (hz : z ≠ 0) : D.act g z ≠ 0 := fun h ↦ hz (by rw [← D.act_inv_act g z, h, map_zero])

/-- The points of the torus. -/
def t (t : Fin D.r → kˣ) : Γ := ⟨D.τ t, D.τ_mem t⟩

lemma act_t (t : Fin D.r → kˣ) (z : Fin D.m → k) (i : Fin D.m) : D.act (D.t t) z i = (torusWeight t (D.χ i) : k) * z i := by
  change ((D.ρ ⟨D.τ t, D.τ_mem t⟩ : Matrix (Fin D.m) (Fin D.m) k) *ᵥ z) i = _
  rw [D.ρ_τ, mulVec_diagonal]

/-- The eigenvectors of the torus. -/
def IsEig (y : Fin D.m → k) : Prop := ∀ t, ∃ c : k, D.act (D.t t) y = c • y

lemma isEig_of_forall {y : Fin D.m → k} {d : Fin D.r → ℤ} (h : ∀ i, y i ≠ 0 → D.χ i = d) : D.IsEig y := fun t ↦ ⟨(torusWeight t d : k), funext fun i ↦ by
  rw [act_t, Pi.smul_apply, smul_eq_mul]
  by_cases hi : y i = 0
  · rw [hi, mul_zero, mul_zero]
  · rw [h i hi]⟩

lemma IsEig.smul {y : Fin D.m → k} (h : D.IsEig y) (a : k) : D.IsEig (a • y) := fun t ↦ by
  obtain ⟨c, hc⟩ := h t
  exact ⟨c, by rw [map_smul, hc, smul_comm]⟩

/-- The normalizer of the torus in the group. -/
def IsNorm (w : Γ) : Prop := (w : GL n k) ∈ torusNormalizer D.τ

lemma IsNorm.act {w : Γ} (hw : D.IsNorm w) {y : Fin D.m → k} (hy : D.IsEig y) : D.IsEig (D.act w y) := fun t ↦ by
  obtain ⟨t', ht'⟩ := (mem_torusNormalizer.mp hw).2 t
  obtain ⟨c, hc⟩ := hy t'
  have h1 : D.t t * w = w * D.t t' := Subtype.ext (by
    change D.τ t * (w : GL n k) = w * D.τ t'
    rw [ht']
    group)
  exact ⟨c, by rw [← act_mul, h1, act_mul, hc, map_smul]⟩

lemma IsNorm.inv {w : Γ} (hw : D.IsNorm w) : D.IsNorm w⁻¹ := (torusNormalizer D.τ).inv_mem hw

section Regular

omit D

/-- The values of a polynomial on normalized vectors, up to powers of the denominator, are regular functions. -/
lemma exists_regular_normalized {ι : Type} (f : MvPolynomial ι k) {a : Γ → k} (ha : a ∈ regularFunctions Γ.subtype) {v : ι → Γ → k}
    (hv : ∀ i, v i ∈ regularFunctions Γ.subtype) :
    ∃ (d : ℕ) (φ : Γ → k), φ ∈ regularFunctions Γ.subtype ∧ ∀ h, a h ≠ 0 → φ h = a h ^ d * eval (fun i ↦ (a h)⁻¹ * v i h) f := by
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨0, fun _ ↦ c, Subalgebra.algebraMap_mem _ c, fun h _ ↦ by rw [eval_C, pow_zero, one_mul]⟩
  | add f g hf hg =>
    obtain ⟨d, φ, hφ, hφf⟩ := hf
    obtain ⟨d', φ', hφ', hφg⟩ := hg
    refine ⟨d + d', a ^ d' * φ + a ^ d * φ', add_mem (mul_mem (pow_mem ha _) hφ) (mul_mem (pow_mem ha _) hφ'), fun h hh ↦ ?_⟩
    change a h ^ d' * φ h + a h ^ d * φ' h = _
    rw [hφf h hh, hφg h hh, map_add]
    ring
  | mul_X f i hf =>
    obtain ⟨d, φ, hφ, hφf⟩ := hf
    refine ⟨d + 1, φ * v i, mul_mem hφ (hv i), fun h hh ↦ ?_⟩
    change φ h * v i h = _
    rw [hφf h hh, map_mul, eval_X, pow_succ]
    field_simp

end Regular

variable [IsAlgClosed k]

/-- The stabilizer of a line is a closed group. -/
lemma isZariskiClosed_stabilizer (y : Fin D.m → k) (A : Subgroup (GL n k)) (hA : ∀ g, g ∈ A ↔ ∃ hg : g ∈ Γ, ∃ c : k, D.act ⟨g, hg⟩ y = c • y) : A.IsZariskiClosed := by
  obtain ⟨R, hR⟩ := D.isRational.exists_polynomial D.isZariskiClosed
  let V (i : Fin D.m) : MvPolynomial (n × n) k := ∑ j, R i j * C (y j)
  have hV (g : Γ) (i : Fin D.m) : eval ((g : GL n k) : Matrix n n k).coords (V i) = D.act g y i := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, eval_C]
    exact congrArg (· * y j) (hR g i j).symm
  refine D.isZariskiClosed.of_forall (fun p : Fin D.m × Fin D.m ↦ V p.1 * C (y p.2) - V p.2 * C (y p.1)) fun g ↦ ?_
  rw [hA]
  constructor
  · rintro ⟨hg, c, hc⟩
    refine ⟨hg, fun p ↦ ?_⟩
    rw [map_sub, map_mul, map_mul, eval_C, eval_C, hV ⟨g, hg⟩, hV ⟨g, hg⟩, hc, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  · rintro ⟨hg, h⟩
    refine ⟨hg, ?_⟩
    by_cases hy : y = 0
    · exact ⟨1, by rw [hy, map_zero, smul_zero]⟩
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
      refine ⟨D.act ⟨g, hg⟩ y j * (y j)⁻¹, funext fun i ↦ ?_⟩
      have h1 := h (i, j)
      rw [map_sub, map_mul, map_mul, eval_C, eval_C, hV ⟨g, hg⟩, hV ⟨g, hg⟩, sub_eq_zero] at h1
      rw [Pi.smul_apply, smul_eq_mul, mul_right_comm, ← h1, mul_assoc, mul_inv_cancel₀ hj, mul_one]

/-- The stabilizer of a line. -/
def lineStabilizer (y : Fin D.m → k) : Subgroup (GL n k) where
  carrier := {g | ∃ hg : g ∈ Γ, ∃ c : k, D.act ⟨g, hg⟩ y = c • y}
  mul_mem' := by
    rintro g h ⟨hg, c, hc⟩ ⟨hh, d, hd⟩
    refine ⟨mul_mem hg hh, c * d, ?_⟩
    have h1 : (⟨g * h, mul_mem hg hh⟩ : Γ) = ⟨g, hg⟩ * ⟨h, hh⟩ := rfl
    rw [h1, act_mul, hd, map_smul, hc, smul_smul, mul_comm]
  one_mem' := ⟨one_mem _, 1, by
    have h1 : (⟨1, one_mem Γ⟩ : Γ) = 1 := rfl
    rw [h1, act_one, one_smul]⟩
  inv_mem' := by
    rintro g ⟨hg, c, hc⟩
    refine ⟨inv_mem hg, c⁻¹, ?_⟩
    have h1 : (⟨g⁻¹, inv_mem hg⟩ : Γ) = ⟨g, hg⟩⁻¹ := rfl
    by_cases hc0 : c = 0
    · have h2 : y = 0 := by
        rw [← D.act_inv_act ⟨g, hg⟩ y, hc, hc0, zero_smul, map_zero]
      rw [h2, map_zero, smul_zero]
    · have h2 : y = c • D.act ⟨g, hg⟩⁻¹ y := by rw [← map_smul, ← hc, act_inv_act]
      rw [h1]
      conv_rhs => rw [h2]
      rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]

/-- Any two eigenvectors of the torus in a closed orbit are conjugate under the normalizer of the torus, up to scalars. -/
theorem exists_norm {y z : Fin D.m → k} (hy : y ∈ D.Z) (hy0 : y ≠ 0) (hye : D.IsEig y) (hz : z ∈ D.Z) (hz0 : z ≠ 0) (hze : D.IsEig z) :
    ∃ w : Γ, D.IsNorm w ∧ ∃ c : k, c ≠ 0 ∧ y = c • D.act w z := by
  obtain ⟨c, hc0, g, hcg⟩ := D.orbit z hz hz0 y hy hy0
  change y = c • D.act g z at hcg
  have hPcl := D.isZariskiClosed_stabilizer z (D.lineStabilizer z) fun g ↦ Iff.rfl
  have hin (t) : (MulAut.conj (g : GL n k)⁻¹).toMonoidHom.comp D.τ t ∈ D.lineStabilizer z := by
    obtain ⟨a, ha⟩ := hye t
    have h4 : (MulAut.conj (g : GL n k)⁻¹).toMonoidHom.comp D.τ t = ((g⁻¹ * D.t t * g : Γ) : GL n k) := by
      change (g : GL n k)⁻¹ * D.τ t * (g : GL n k)⁻¹⁻¹ = _
      rw [inv_inv]
      rfl
    rw [h4]
    refine ⟨(g⁻¹ * D.t t * g).2, a, ?_⟩
    have h2 : D.act g z = c⁻¹ • y := by rw [hcg, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    change D.act (g⁻¹ * D.t t * g) z = a • z
    rw [act_mul, act_mul, h2, map_smul, ha, smul_comm, ← h2, map_smul, act_inv_act]
  have hin' (t) : D.τ t ∈ D.lineStabilizer z := by
    obtain ⟨a, ha⟩ := hze t
    exact ⟨D.τ_mem t, a, ha⟩
  obtain ⟨q, ⟨hqΓ, a, ha⟩, hcomm⟩ := exists_conj_commute hPcl (D.isTorusHom.conj (g : GL n k)⁻¹) D.isTorusHom hin hin'
  let q' : Γ := ⟨q, hqΓ⟩
  let w : Γ := g * q'⁻¹
  have hw (t) : (w : GL n k)⁻¹ * D.τ t * (w : GL n k) = q * (MulAut.conj (g : GL n k)⁻¹).toMonoidHom.comp D.τ t * q⁻¹ := by
    change ((g : GL n k) * q⁻¹)⁻¹ * D.τ t * ((g : GL n k) * q⁻¹) = q * ((g : GL n k)⁻¹ * D.τ t * (g : GL n k)⁻¹⁻¹) * q⁻¹
    group
  have hw1 (t) : (w : GL n k)⁻¹ * D.τ t * (w : GL n k) ∈ Set.range D.τ := by
    refine D.maximal ((MulAut.conj q).toMonoidHom.comp ((MulAut.conj (g : GL n k)⁻¹).toMonoidHom.comp D.τ)) ((D.isTorusHom.conj _).conj q) (fun t ↦ ?_) (fun t t' ↦ ?_) t |>.imp
      fun t' ht' ↦ ?_
    · obtain ⟨h1, -⟩ := hin t
      exact mul_mem (mul_mem hqΓ h1) (inv_mem hqΓ)
    · exact (hcomm t' t).symm
    · rw [ht', hw]
      rfl
  have hw2 (t) : (w : GL n k) * D.τ t * (w : GL n k)⁻¹ ∈ Set.range D.τ := by
    refine D.maximal ((MulAut.conj (w : GL n k)).toMonoidHom.comp D.τ) (D.isTorusHom.conj _) (fun t ↦ ?_) (fun t t' ↦ ?_) t |>.imp fun t' ht' ↦ ht'
    · exact mul_mem (mul_mem w.2 (D.τ_mem t)) (inv_mem w.2)
    · obtain ⟨t₁, ht₁⟩ := hw1 t
      have h1 : D.τ t = MulAut.conj (w : GL n k) (D.τ t₁) := by
        rw [MulAut.conj_apply, ht₁]
        group
      rw [h1]
      exact ((Commute.all t₁ t').map D.τ).map (MulAut.conj (w : GL n k))
  refine ⟨w, ⟨hw2, hw1⟩, ?_⟩
  change D.act q' z = a • z at ha
  have ha0 : a ≠ 0 := fun h ↦ D.act_ne_zero q' hz0 (by rw [ha, h, zero_smul])
  have ha' : D.act q'⁻¹ z = a⁻¹ • z := by
    have h1 : z = a • D.act q'⁻¹ z := by rw [← map_smul, ← ha, act_inv_act]
    conv_rhs => rw [h1]
    rw [smul_smul, inv_mul_cancel₀ ha0, one_smul]
  refine ⟨c * a, mul_ne_zero hc0 ha0, ?_⟩
  rw [hcg, act_mul, ha', map_smul, smul_smul, mul_assoc, mul_inv_cancel₀ ha0, mul_one]

section Lower

variable {P : GL n k} {N : n → ℤ} {M : Fin D.m → ℤ} {σ : kˣ → GL n k} (hσ : IsOneParameter P N σ) (hσΓ : ∀ s, σ s ∈ Γ)
  (hσρ : ∀ s, (D.ρ ⟨σ s, hσΓ s⟩ : Matrix (Fin D.m) (Fin D.m) k) = diagonal fun i ↦ ((s ^ M i : kˣ) : k)) {y : Fin D.m → k} {i₀ : Fin D.m}
  (hle : ∀ z ∈ D.Z, ∀ i, z i ≠ 0 → M i ≤ M i₀)

include hσ hσρ hle in
/-- Lower matrices do not change the coordinate of the largest weight. -/
lemma act_lower {l : Γ} (hl : IsLowerFor P N (l : GL n k)) {x : Fin D.m → k} (hx : x ∈ D.Z) : D.act l x i₀ = x i₀ := by
  have h1 := D.isRational.of_isLowerFor D.isZariskiClosed hσ hσΓ l.2 hl hσρ i₀
  change ∑ j, (D.ρ l : Matrix (Fin D.m) (Fin D.m) k) i₀ j * x j = x i₀
  rw [Finset.sum_eq_single i₀, h1 i₀ le_rfl, Matrix.one_apply_eq, one_mul]
  · intro j _ hj
    by_cases hxj : x j = 0
    · rw [hxj, mul_zero]
    · rw [h1 j (hle x hx j hxj), Matrix.one_apply_ne hj.symm, zero_mul]
  · exact fun h0 ↦ (h0 (Finset.mem_univ i₀)).elim

variable (hyZ : y ∈ D.Z) (hi₀ : y i₀ ≠ 0) (hup : ∀ q : Γ, IsUpperFor P N (q : GL n k) → ∃ c : k, D.act q y = c • y)

include hσ hσρ hle hyZ hi₀ hup in
/-- A polynomial that is zero on the orbit of `y` under the lower matrices is zero at all points with the same coordinate `i₀`. -/
lemma eval_eq_zero_of_lower (f : MvPolynomial (Fin D.m) k) (hf : ∀ l : Γ, IsLowerFor P N (l : GL n k) → eval (D.act l y) f = 0) {z : Fin D.m → k} (hz : z ∈ D.Z)
    (hzi : z i₀ = y i₀) : eval z f = 0 := by
  obtain ⟨F, hF1, hF⟩ := exists_lower_mul_upper D.isZariskiClosed hσ hσΓ
  have hvec (i) : (fun g : Γ ↦ D.act g y i) ∈ regularFunctions Γ.subtype := D.isRational.dual_mulVec_mem (LinearMap.proj i) y
  have hy0 : y ≠ 0 := fun h ↦ hi₀ (by rw [h, Pi.zero_apply])
  have hz0 : z ≠ 0 := fun h ↦ hi₀ (by rw [← hzi, h, Pi.zero_apply])
  obtain ⟨c, hc, g, hcg⟩ := D.orbit y hyZ hy0 z hz hz0
  change z = c • D.act g y at hcg
  obtain ⟨d, φ, hφ, hφf⟩ := exists_regular_normalized f (hvec i₀) (v := fun i g ↦ y i₀ * D.act g y i) fun i ↦ by
    have h1 : (fun g : Γ ↦ y i₀ * D.act g y i) = y i₀ • fun g : Γ ↦ D.act g y i := rfl
    rw [h1]
    exact Subalgebra.smul_mem _ (hvec i) _
  have hFreg : (fun g : Γ ↦ eval ((g : GL n k) : Matrix n n k).coords F) ∈ regularFunctions Γ.subtype := eval_coords_mem_regularFunctions Γ.subtype F
  have hF1' : eval (((1 : Γ) : GL n k) : Matrix n n k).coords F ≠ 0 := by
    rw [OneMemClass.coe_one, Units.val_one]
    exact hF1
  have hφ0 (h : Γ) : φ h = 0 := by
    by_contra hne
    obtain ⟨g, -, hg, hg'⟩ := D.isIrreducibleGroup _ hφ _ hFreg h trivial 1 trivial hne hF1'
    obtain ⟨l, hl, q, hq, hglq, hlow, hupq⟩ := hF g g.2 hg'
    have h1 : g = (⟨l, hl⟩ : Γ) * ⟨q, hq⟩ := Subtype.ext hglq
    obtain ⟨a, ha⟩ := hup ⟨q, hq⟩ hupq
    have ha0 : a ≠ 0 := fun h ↦ D.act_ne_zero ⟨q, hq⟩ hy0 (by rw [ha, h, zero_smul])
    have h2 : D.act g y = a • D.act ⟨l, hl⟩ y := by rw [h1, act_mul, ha, map_smul]
    have h3 : D.act g y i₀ = a * y i₀ := by rw [h2, Pi.smul_apply, smul_eq_mul, D.act_lower hσ hσΓ hσρ hle (l := ⟨l, hl⟩) hlow hyZ]
    have h4 : D.act g y i₀ ≠ 0 := by
      rw [h3]
      exact mul_ne_zero ha0 hi₀
    refine hg ?_
    rw [hφf g h4]
    have h5 : (fun i ↦ (D.act g y i₀)⁻¹ * (y i₀ * D.act g y i)) = D.act ⟨l, hl⟩ y := funext fun i ↦ by
      rw [h3, h2, Pi.smul_apply, smul_eq_mul]
      field_simp
    rw [h5, hf ⟨l, hl⟩ hlow, mul_zero]
  have h1 : c * D.act g y i₀ = y i₀ := by
    rw [← hzi, hcg]
    rfl
  have h2 : D.act g y i₀ ≠ 0 := fun h ↦ hi₀ (by rw [← h1, h, mul_zero])
  have h3 := hφf g h2
  rw [hφ0] at h3
  have h4 : (fun i ↦ (D.act g y i₀)⁻¹ * (y i₀ * D.act g y i)) = z := funext fun i ↦ by
    rw [← h1, hcg, Pi.smul_apply, smul_eq_mul]
    field_simp
  rw [h4] at h3
  exact (mul_eq_zero.mp h3.symm).resolve_left (pow_ne_zero _ h2)

include hσ hσρ hle hyZ hi₀ hup in
/-- The points with the same coordinate `i₀` as `y` form one orbit under the lower matrices. -/
lemma exists_lower_eq {x : Fin D.m → k} (hx : x ∈ D.Z) (hxi : x i₀ = y i₀) : ∃ l : Γ, IsLowerFor P N (l : GL n k) ∧ x = D.act l y := by
  let U : Subgroup (GL n k) := Γ ⊓ lowerGroup P N
  have hUΓ : U ≤ Γ := inf_le_left
  let W : Set (Fin D.m → k) := {x | x ∈ D.Z ∧ x i₀ = y i₀}
  have hWs (u : U) (z : Fin D.m → k) (hz : z ∈ W) : (D.ρ.comp (inclusion hUΓ) u : Matrix (Fin D.m) (Fin D.m) k) *ᵥ z ∈ W :=
    ⟨D.mulVec_mem _ z hz.1, (D.act_lower hσ hσΓ hσρ hle (l := inclusion hUΓ u) u.2.2 hz.1).trans hz.2⟩
  have hdense (f : MvPolynomial (Fin D.m) k) (hf : ∀ u : U, eval ((D.ρ.comp (inclusion hUΓ) u : Matrix (Fin D.m) (Fin D.m) k) *ᵥ y) f = 0) (z : Fin D.m → k) (hz : z ∈ W) :
      eval z f = 0 :=
    D.eval_eq_zero_of_lower hσ hσΓ hσρ hle hyZ hi₀ hup f (fun l hl ↦ hf ⟨l, Subgroup.mem_inf.mpr ⟨l.2, hl⟩⟩) hz.1 hz.2
  obtain ⟨u, hu⟩ := (D.isRational.comp_inclusion hUΓ).exists_mulVec_eq_of_dense (isZariskiClosed_inf_lowerGroup D.isZariskiClosed P N) (M := M)
    (fun u i j hij ↦ D.isRational.of_isLowerFor D.isZariskiClosed hσ hσΓ u.2.1 u.2.2 hσρ i j hij) (W := W) hWs (y := y) ⟨hyZ, rfl⟩ hdense (x := x) ⟨hx, hxi⟩
  exact ⟨inclusion hUΓ u, u.2.2, hu⟩

end Lower

/-- There is an eigenvector `y` of the torus in the closed orbit, and a coordinate `i₀`, with the following properties. `y` is also an eigenvector of the centralizer of the torus. There is
a one-parameter subgroup of the torus, `s ↦ τ (s ^ e)`, such that `i₀` has the largest weight in the orbit. The points `x` of the orbit with `x i₀ = y i₀` are the points `l y`, where `l` is in
the group and is the identity plus a part that lowers the weights. -/
theorem exists_top : ∃ (P : GL n k) (χn : n → Fin D.r → ℤ) (e : Fin D.r → ℤ) (y : Fin D.m → k) (i₀ : Fin D.m),
    (∀ t, ((P⁻¹ * D.τ t * P : GL n k) : Matrix n n k) = diagonal fun i ↦ (torusWeight t (χn i) : k)) ∧ y ∈ D.Z ∧ y i₀ ≠ 0 ∧ (∀ i, y i ≠ 0 → D.χ i = D.χ i₀) ∧
      (∀ g : Γ, (∀ t, Commute (g : GL n k) (D.τ t)) → ∃ c : k, D.act g y = c • y) ∧ (∀ z ∈ D.Z, ∀ i, z i ≠ 0 → ∑ c, D.χ i c * e c ≤ ∑ c, D.χ i₀ c * e c) ∧
      (∀ i j, ∑ c, D.χ i c * e c = ∑ c, D.χ j c * e c → D.χ i = D.χ j) ∧ (∀ i j, ∑ c, χn i c * e c = ∑ c, χn j c * e c → χn i = χn j) ∧
      ∀ x ∈ D.Z, x i₀ = y i₀ → ∃ l : Γ, IsLowerFor P (fun i ↦ ∑ c, χn i c * e c) (l : GL n k) ∧ x = D.act l y := by
  classical
  have hinf := IsAlgClosed.instInfinite (K := k)
  obtain ⟨P, χn, hP⟩ := exists_basisMatrix D.isTorusHom
  obtain ⟨e, he⟩ := exists_separating_vector (Finset.univ.image χn ∪ Finset.univ.image D.χ)
  have hsepn (i j) (hij : ∑ c, χn i c * e c = ∑ c, χn j c * e c) : χn i = χn j :=
    he _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))) _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))) hij
  have hsep (i j) (hij : ∑ c, D.χ i c * e c = ∑ c, D.χ j c * e c) : D.χ i = D.χ j :=
    he _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))) _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))) hij
  let N (i : n) : ℤ := ∑ c, χn i c * e c
  let M (i : Fin D.m) : ℤ := ∑ c, D.χ i c * e c
  let σ (s : kˣ) : GL n k := D.τ fun c ↦ s ^ e c
  have hσ : IsOneParameter P N σ := isOneParameter_of_torus hP e
  have hσΓ (s) : σ s ∈ Γ := D.τ_mem _
  have hσρ (s : kˣ) : (D.ρ ⟨σ s, hσΓ s⟩ : Matrix (Fin D.m) (Fin D.m) k) = diagonal fun i ↦ ((s ^ M i : kˣ) : k) := by
    rw [D.ρ_τ]
    congr 1
    funext i
    rw [torusWeight_zpow]
  -- the largest weight
  let A : Finset (Fin D.m) := Finset.univ.filter fun i ↦ ∃ z ∈ D.Z, z i ≠ 0
  have hA : A.Nonempty := by
    obtain ⟨z, hz, hz0⟩ := D.exists_ne
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hz0
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, z, hz, hi⟩⟩
  obtain ⟨i₁, hi₁, hmaxN⟩ := A.exists_max_image M hA
  obtain ⟨-, z₁, hz₁, hz₁i⟩ := Finset.mem_filter.mp hi₁
  have hle (z) (hz : z ∈ D.Z) (i) (hi : z i ≠ 0) : M i ≤ M i₁ := hmaxN i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, z, hz, hi⟩)
  let b := Pi.basisFun k (Fin D.m)
  have hb (z : Fin D.m → k) (i) : b.repr z i = z i := Pi.basisFun_repr k (Fin D.m) z i
  -- the part of largest weight
  let Zt : Set (Fin D.m → k) := D.Z ∩ {z | ∀ l ∈ {l : (Fin D.m → k) →ₗ[k] k | ∃ i, M i ≠ M i₁ ∧ l = LinearMap.proj i}, l z = 0}
  have hZt (z) : z ∈ Zt ↔ z ∈ D.Z ∧ ∀ i, M i ≠ M i₁ → z i = 0 :=
    and_congr_right fun _ ↦ ⟨fun h i hi ↦ h _ ⟨i, hi, rfl⟩, by rintro h _ ⟨i, hi, rfl⟩; exact h i hi⟩
  have hZtcl : MvPolynomial.IsZariskiClosed Zt := D.closed.inter (isZariskiClosed_forms _)
  have hZtne : ∃ z ∈ Zt, z ≠ 0 := by
    let z : Fin D.m → k := ∑ i, (if M i = M i₁ then b.repr z₁ i else 0) • b i
    have hzi (i) : z i = if M i = M i₁ then z₁ i else 0 := by
      rw [← hb z i, b.repr_sum_self, hb]
    refine ⟨z, (hZt z).mpr ⟨?_, fun i hi ↦ by rw [hzi, ite_eq_right hi]⟩, fun h ↦ hz₁i ?_⟩
    · refine mem_of_highest_weight b M (σ := fun s ↦ D.ρ ⟨σ s, hσΓ s⟩) (fun s i ↦ ?_) D.closed D.smul_mem (fun s z hz ↦ D.mulVec_mem _ z hz) hz₁ fun i hi ↦ ?_
      · rw [hσρ, Pi.basisFun_apply, diagonal_mulVec_single, mul_one, ← Pi.single_smul, smul_eq_mul, mul_one]
      · rw [hb] at hi
        exact hle z₁ hz₁ i hi
    · have h1 := hzi i₁
      rw [h, ite_eq_left rfl] at h1
      exact h1.symm
  -- an eigenvector of the centralizer of the torus
  let Λ : Subgroup (GL n k) := Γ ⊓ centralizer (Set.range D.τ)
  have hΛΓ : Λ ≤ Γ := inf_le_left
  obtain ⟨-, hΛi⟩ := isIrreducibleGroup_centralizer_torus D.isZariskiClosed D.isIrreducibleGroup D.isTorusHom D.τ_mem
  have hΛn : Group.IsNilpotent Λ := isNilpotent_centralizer_torus D.isZariskiClosed D.isIrreducibleGroup D.isTorusHom D.τ_mem D.maximal
  have hΛs : Group.IsSolvable Λ := inferInstance
  have hρΛ : IsIrreducibleFor (D.ρ.comp (inclusion hΛΓ)) (Set.univ : Set Λ) := (D.isRational.comp_inclusion hΛΓ).isIrreducibleFor hΛi
  have hblock (g : Γ) (hg : ∀ s, Commute (g : GL n k) (σ s)) (i j) (hij : M i ≠ M j) : (D.ρ g : Matrix (Fin D.m) (Fin D.m) k) i j = 0 := by
    obtain ⟨s, hs⟩ := exists_zpow_ne (k := k) hij
    have h1 : g * ⟨σ s, hσΓ s⟩ = ⟨σ s, hσΓ s⟩ * g := Subtype.ext (hg s).eq
    have h2 : (D.ρ g : Matrix (Fin D.m) (Fin D.m) k) * diagonal (fun i ↦ ((s ^ M i : kˣ) : k)) = diagonal (fun i ↦ ((s ^ M i : kˣ) : k)) * (D.ρ g : Matrix (Fin D.m) (Fin D.m) k) := by
      rw [← hσρ s, ← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul, h1]
    have h3 := congrFun (congrFun h2 i) j
    rw [mul_diagonal, diagonal_mul, mul_comm] at h3
    by_contra hne
    exact hs (Units.ext (mul_right_cancel₀ hne h3)).symm
  obtain ⟨y, hyt, hy0, hfix⟩ := exists_fixed_line hρΛ hZtcl (fun c hc z hz ↦ (hZt _).mpr ⟨D.smul_mem c hc z ((hZt z).mp hz).1, fun i hi ↦ by
    rw [Pi.smul_apply, ((hZt z).mp hz).2 i hi, smul_zero]⟩) (fun g z hz ↦ (hZt _).mpr ⟨D.mulVec_mem _ z ((hZt z).mp hz).1, fun i hi ↦ by
    change ∑ j, (D.ρ.comp (inclusion hΛΓ) g : Matrix (Fin D.m) (Fin D.m) k) i j * z j = 0
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : M j = M i₁
    · rw [show (D.ρ.comp (inclusion hΛΓ) g : Matrix (Fin D.m) (Fin D.m) k) i j = 0 from
        hblock (inclusion hΛΓ g) (fun s ↦ (mem_centralizer_iff.mp g.2.2 _ ⟨_, rfl⟩).symm) i j (fun h ↦ hi (h.trans hj)), zero_mul]
    · rw [((hZt z).mp hz).2 j hj, mul_zero]⟩) hZtne
  obtain ⟨hyZ, hytop⟩ := (hZt y).mp hyt
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy0
  have hMi₀ : M i₀ = M i₁ := by
    by_contra h
    exact hi₀ (hytop i₀ h)
  have hytop' (i) (hi : y i ≠ 0) : M i = M i₀ := by
    rw [hMi₀]
    by_contra h
    exact hi (hytop i h)
  have hle' (z) (hz : z ∈ D.Z) (i) (hi : z i ≠ 0) : M i ≤ M i₀ := hMi₀ ▸ hle z hz i hi
  have hcent (g : Γ) (hg : ∀ t, Commute (g : GL n k) (D.τ t)) : ∃ c : k, D.act g y = c • y :=
    hfix ⟨g, Subgroup.mem_inf.mpr ⟨g.2, mem_centralizer_iff.mpr (by rintro _ ⟨t, rfl⟩; exact (hg t).eq.symm)⟩⟩
  refine ⟨P, χn, e, y, i₀, hP, hyZ, hi₀, fun i hi ↦ hsep _ _ (hytop' i hi), hcent, hle', hsep, hsepn, ?_⟩
  -- the action of upper matrices
  have hupact (q : Γ) (hq : IsUpperFor P N (q : GL n k)) : ∃ c : k, D.act q y = c • y := by
    obtain ⟨γ, hγ, hγ1, -, hγ2⟩ := exists_limit D.isZariskiClosed hσ hσΓ q.2 hq
    obtain ⟨h1, h2⟩ := hγ2 D.isRational hσρ
    obtain ⟨c, hc⟩ := hcent ⟨γ, hγ⟩ fun t ↦ commute_of_diagonal hP (fun i j hij ↦ by rw [hγ1, ite_eq_right fun h ↦ hij (hsepn i j h)]) t
    refine ⟨c, ?_⟩
    rw [← hc]
    funext i
    change ∑ j, (D.ρ q : Matrix (Fin D.m) (Fin D.m) k) i j * y j = ∑ j, (D.ρ ⟨γ, hγ⟩ : Matrix (Fin D.m) (Fin D.m) k) i j * y j
    rcases lt_or_ge (M i₀) (M i) with hlt | hge
    · have h3 : D.act q y i = 0 := by
        by_contra hne
        exact absurd (hle' _ (D.act_mem q hyZ) i hne) (not_le.mpr hlt)
      refine Eq.trans h3 (Eq.symm (Finset.sum_eq_zero fun j _ ↦ ?_))
      by_cases hyj : y j = 0
      · rw [hyj, mul_zero]
      · rw [h2, ite_eq_right (by rw [hytop' j hyj]; exact hlt.ne'), zero_mul]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hyj : y j = 0
      · rw [hyj, mul_zero, mul_zero]
      · rw [h2]
        have hj := hytop' j hyj
        split_ifs with hij
        · rfl
        · have h3 : (D.ρ q : Matrix (Fin D.m) (Fin D.m) k) i j = 0 := by
            by_contra hne
            exact hij (le_antisymm (hj.symm ▸ hge) (h1 i j hne))
          rw [h3]
  exact fun x hx hxi ↦ D.exists_lower_eq hσ hσΓ hσρ hle' hyZ hi₀ hupact hx hxi

omit D in
/-- A lower matrix goes to the identity under conjugation by the one-parameter subgroup. So a polynomial that is not zero at the identity is not zero at some conjugate. -/
lemma exists_conj_eval_ne_zero (hΓ : Γ.IsZariskiClosed) {P : GL n k} {N : n → ℤ} {σ : kˣ → GL n k} (hσ : IsOneParameter P N σ) (hσΓ : ∀ s, σ s ∈ Γ) {l : GL n k} (hl : l ∈ Γ)
    (hlow : IsLowerFor P N l) {F : MvPolynomial (n × n) k} (hF : eval (1 : Matrix n n k).coords F ≠ 0) :
    ∃ s, eval ((σ s * l * (σ s)⁻¹ : GL n k) : Matrix n n k).coords F ≠ 0 := by
  by_contra hall
  push Not at hall
  obtain ⟨γ, hγ, hγ1, hγF, -⟩ := exists_limit hΓ hσ.neg (fun s ↦ hσΓ s⁻¹) hl hlow.isUpperFor
  have hγ1' : γ = 1 := by
    have h3 : P⁻¹ * γ * P = 1 := Units.ext (Matrix.ext fun i j ↦ by
      rw [hγ1 i j, Units.val_one]
      split_ifs with h
      · exact hlow i j (neg_injective h).ge
      · rw [Matrix.one_apply_ne fun h0 ↦ h (congrArg (fun i ↦ -N i) h0)])
    have h4 : γ = P * (P⁻¹ * γ * P) * P⁻¹ := by group
    rw [h4, h3, mul_one, mul_inv_cancel]
  have h1 := hγF F fun s ↦ hall s⁻¹
  rw [hγ1', Units.val_one] at h1
  exact hF h1

/-- There is an eigenvector `y` of the torus `T` in the closed orbit, and a coordinate `i₀` with `y i₀ ≠ 0`, with the following property. Let `S` be a torus in `T`. If `x` is in the orbit with
`x i₀ ≠ 0`, and `S` acts on `x` and `y` by the same character, then `x` is a multiple of `c y`, where `c` is in the centralizer of `S`. -/
theorem exists_centralizer : ∃ (y : Fin D.m → k) (i₀ : Fin D.m) (e : Fin D.r → ℤ), y ∈ D.Z ∧ y i₀ ≠ 0 ∧ (∀ i, y i ≠ 0 → D.χ i = D.χ i₀) ∧
    (∀ g : Γ, (∀ t, Commute (g : GL n k) (D.τ t)) → ∃ c : k, D.act g y = c • y) ∧ (∀ z ∈ D.Z, ∀ i, z i ≠ 0 → ∑ c, D.χ i c * e c ≤ ∑ c, D.χ i₀ c * e c) ∧
    (∀ i j, ∑ c, D.χ i c * e c = ∑ c, D.χ j c * e c → D.χ i = D.χ j) ∧
    ∀ {r' : ℕ} (S : (Fin r' → kˣ) →* Γ), IsTorusHom (Γ.subtype.comp S) → (∀ s, ∃ t, S s = D.t t) → ∀ x ∈ D.Z, x i₀ ≠ 0 →
      (∀ s, ∃ a : k, D.act (S s) x = a • x ∧ D.act (S s) y = a • y) → ∃ c : Γ, (∀ s, Commute c (S s)) ∧ ∃ a : k, a ≠ 0 ∧ x = a • D.act c y := by
  classical
  have hinf := IsAlgClosed.instInfinite (K := k)
  obtain ⟨P, χn, e, y, i₀, hP, hyZ, hi₀, hytop, hcent, hle, hsep, hsepn, hlow⟩ := D.exists_top
  refine ⟨y, i₀, e, hyZ, hi₀, hytop, hcent, hle, hsep, fun {r'} S hS hSτ x hx hxi hchar ↦ ?_⟩
  let σ (s : kˣ) : GL n k := D.τ fun c ↦ s ^ e c
  have hσ : IsOneParameter P (fun i ↦ ∑ c, χn i c * e c) σ := isOneParameter_of_torus hP e
  have hσΓ (s) : σ s ∈ Γ := D.τ_mem _
  have ha₀ : y i₀ * (x i₀)⁻¹ ≠ 0 := mul_ne_zero hi₀ (inv_ne_zero hxi)
  obtain ⟨l, hl, hxl⟩ := hlow ((y i₀ * (x i₀)⁻¹) • x) (D.smul_mem _ ha₀ x hx) (by
    rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel_right₀ hxi])
  -- the one-parameter subgroup of `S`
  obtain ⟨P', χ', hP'⟩ := exists_basisMatrix hS
  obtain ⟨ψ, hψ⟩ := exists_weights_of_diagonal (D.isRational.isTorusHom hS) fun s ↦ by
    obtain ⟨t, ht⟩ := hSτ s
    refine ⟨fun i ↦ (torusWeight t (D.χ i) : k), ?_⟩
    change (D.ρ (S s) : Matrix (Fin D.m) (Fin D.m) k) = _
    rw [ht]
    exact D.ρ_τ t
  obtain ⟨e', he'⟩ := exists_separating_vector (Finset.univ.image χ')
  let N' (i : n) : ℤ := ∑ c, χ' i c * e' c
  let M' (i : Fin D.m) : ℤ := ∑ c, ψ i c * e' c
  have hsep' (i j) (hij : N' i = N' j) : χ' i = χ' j := he' _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)) _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)) hij
  let σ' (s : kˣ) : GL n k := (S fun c ↦ s ^ e' c : GL n k)
  have hσ' : IsOneParameter P' N' σ' := isOneParameter_of_torus hP' e'
  have hσ'Γ (s) : σ' s ∈ Γ := (S fun c ↦ s ^ e' c).2
  have hσ'ρ (s : kˣ) : (D.ρ ⟨σ' s, hσ'Γ s⟩ : Matrix (Fin D.m) (Fin D.m) k) = diagonal fun i ↦ ((s ^ M' i : kˣ) : k) := by
    refine (hψ fun c ↦ s ^ e' c).trans ?_
    congr 1
    funext i
    rw [torusWeight_zpow]
  have hactS (s : kˣ) (z : Fin D.m → k) (i) : D.act ⟨σ' s, hσ'Γ s⟩ z i = ((s ^ M' i : kˣ) : k) * z i := by
    rw [act_def, hσ'ρ, mulVec_diagonal]
  -- the weights of `x` and `y`
  have hMxy (i j) (hi : x i ≠ 0) (hj : y j ≠ 0) : M' i = M' j := by
    by_contra hne
    obtain ⟨s, hs⟩ := exists_zpow_ne (k := k) hne
    obtain ⟨a, hax, hay⟩ := hchar fun c ↦ s ^ e' c
    have h1 := (hactS s x i).symm.trans (congrFun hax i)
    have h2 := (hactS s y j).symm.trans (congrFun hay j)
    rw [Pi.smul_apply, smul_eq_mul] at h1 h2
    exact hs (Units.ext ((mul_right_cancel₀ hi h1).trans (mul_right_cancel₀ hj h2).symm))
  have hMx (i) (hi : x i ≠ 0) : M' i = M' i₀ := hMxy i i₀ hi hi₀
  have hMy (j) (hj : y j ≠ 0) : M' j = M' i₀ := (hMxy i₀ j hxi hj).symm
  -- go to the big cell of `S`
  obtain ⟨F, hF1, hF⟩ := exists_lower_mul_upper D.isZariskiClosed hσ' hσ'Γ
  obtain ⟨s, hs⟩ := exists_conj_eval_ne_zero D.isZariskiClosed hσ hσΓ l.2 hl hF1
  let t₀ : Γ := D.t fun c ↦ s ^ e c
  let g : Γ := t₀ * l * t₀⁻¹
  obtain ⟨l', hl', q, hq, hglq, hlow', hup⟩ := hF (g : GL n k) g.2 hs
  let l₁ : Γ := ⟨l', hl'⟩
  let q₁ : Γ := ⟨q, hq⟩
  have hg : g = l₁ * q₁ := Subtype.ext hglq
  obtain ⟨γ, hγ, hγ1, -, hγ2⟩ := exists_limit D.isZariskiClosed hσ' hσ'Γ hq hup
  obtain ⟨-, h2⟩ := hγ2 D.isRational hσ'ρ
  let γ₁ : Γ := ⟨γ, hγ⟩
  obtain ⟨b, hb⟩ := D.isEig_of_forall hytop fun c ↦ s ^ e c
  have hb' : D.act t₀ y = b • y := hb
  have hy0 : y ≠ 0 := fun h ↦ hi₀ (by rw [h, Pi.zero_apply])
  have hb0 : b ≠ 0 := fun h ↦ D.act_ne_zero t₀ hy0 (by rw [hb', h, zero_smul])
  let x₁ : Fin D.m → k := D.act g y
  have hx₁ : D.act t₀ ((y i₀ * (x i₀)⁻¹) • x) = b • x₁ := by
    change _ = b • D.act g y
    rw [hxl, ← map_smul, ← hb', ← act_mul, ← act_mul]
    congr 2
    change t₀ * l = t₀ * l * t₀⁻¹ * t₀
    rw [inv_mul_cancel_right]
  have hMx₁ (i) (hi : x₁ i ≠ 0) : M' i = M' i₀ := by
    refine hMx i fun h ↦ hi ?_
    have h3 := congrFun hx₁ i
    rw [D.act_t, Pi.smul_apply, Pi.smul_apply, h, smul_zero, mul_zero, smul_eq_mul] at h3
    exact (mul_eq_zero.mp h3.symm).resolve_left hb0
  have hx₁γ : x₁ = D.act γ₁ y := by
    have h3 : D.act l₁⁻¹ x₁ = D.act q₁ y := by
      change D.act l₁⁻¹ (D.act g y) = _
      rw [hg, act_mul, act_inv_act]
    funext i
    change x₁ i = ∑ j, (D.ρ γ₁ : Matrix (Fin D.m) (Fin D.m) k) i j * y j
    by_cases hi : M' i = M' i₀
    · have h4 : D.act l₁⁻¹ x₁ i = x₁ i := by
        have h5 := D.isRational.of_isLowerFor D.isZariskiClosed hσ' hσ'Γ (l₁⁻¹).2 hlow'.inv hσ'ρ i
        change ∑ j, (D.ρ l₁⁻¹ : Matrix (Fin D.m) (Fin D.m) k) i j * x₁ j = x₁ i
        rw [Finset.sum_eq_single i, h5 i le_rfl, Matrix.one_apply_eq, one_mul]
        · intro j _ hj
          by_cases hxj : x₁ j = 0
          · rw [hxj, mul_zero]
          · rw [h5 j ((hMx₁ j hxj).trans hi.symm).le, Matrix.one_apply_ne hj.symm, zero_mul]
        · exact fun h0 ↦ (h0 (Finset.mem_univ i)).elim
      rw [← h4, h3]
      change ∑ j, (D.ρ q₁ : Matrix (Fin D.m) (Fin D.m) k) i j * y j = _
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hyj : y j = 0
      · rw [hyj, mul_zero, mul_zero]
      · rw [h2, ite_eq_left (hi.trans (hMy j hyj).symm)]
    · have h4 : x₁ i = 0 := by
        by_contra h5
        exact hi (hMx₁ i h5)
      rw [h4]
      refine Eq.symm (Finset.sum_eq_zero fun j _ ↦ ?_)
      by_cases hyj : y j = 0
      · rw [hyj, mul_zero]
      · rw [h2, ite_eq_right fun h ↦ hi (h.trans (hMy j hyj)), zero_mul]
  refine ⟨t₀⁻¹ * γ₁, fun s' ↦ ?_, (y i₀ * (x i₀)⁻¹)⁻¹ * b, mul_ne_zero (inv_ne_zero ha₀) hb0, ?_⟩
  · refine Commute.mul_left (Commute.inv_left ?_) (Subtype.ext ?_)
    · obtain ⟨t', ht'⟩ := hSτ s'
      rw [ht']
      exact Subtype.ext ((Commute.all _ _).map D.τ).eq
    · exact (commute_of_diagonal hP' (fun i j hij ↦ by rw [hγ1, ite_eq_right fun h ↦ hij (hsep' i j h)]) s').eq
  · have h3 : D.act t₀⁻¹ (b • x₁) = (y i₀ * (x i₀)⁻¹) • x := by rw [← hx₁, act_inv_act]
    rw [mul_smul, act_mul, ← hx₁γ, ← map_smul _ b, h3, smul_smul, inv_mul_cancel₀ ha₀, one_smul]

end OrbitData

end Subgroup
