/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.LinearGroup.ClosedOrbitTori

/-!
# Normal unipotent subgroups of the centralizer of a torus act trivially on simple representations

Let `Γ` be a closed irreducible group of matrices over an algebraically closed field, `T` a maximal torus of `Γ`, and `S` a torus in `T`. Let `R` be an irreducible solvable group of unipotent
elements of the centralizer `C` of `S`, which is normal in `C`.

* `Subgroup.CentralizerData`: these data, for a representation.
* `Subgroup.CentralizerData.act_eq_of_isEig`: `R` fixes the points of a closed orbit that `T` fixes.
* `Subgroup.CentralizerData.act_eq`: `R` acts trivially on simple rational representations of `Γ`.

The proof of the first statement. Let `z` be a point that `T` fixes. By Borel's fixed point theorem, the closure of the orbit of `z` under `R` has a point `y` that is fixed by `R` and `T`. By
`exists_centralizer`, the orbit of `y` under `C` contains all points near `y` on which `S` acts in the same way. So it contains some `h z` with `h` in `R`, and also `z`. Since `R` is normal in
`C`, it fixes all points of this orbit.

The proof of the second statement (Luna). Use the first statement for the dual representation. This gives linear forms that are invariant under `R` and are not zero at the points that `T` fixes.
So the invariant forms have no common zero on the closed orbit, and the orbits of `R` on it are finite.
-/

open MvPolynomial Matrix

universe u

namespace Subgroup

variable {k : Type u} [Field k] {n : Type} [Fintype n] [DecidableEq n]

/-- The linear form defined by a vector. -/
def dotForm {m : ℕ} (l : Fin m → k) : (Fin m → k) →ₗ[k] k where
  toFun v := l ⬝ᵥ v
  map_add' := dotProduct_add l
  map_smul' c v := dotProduct_smul c l v

lemma dotForm_apply {m : ℕ} (l v : Fin m → k) : dotForm l v = l ⬝ᵥ v := rfl

variable {Γ : Subgroup (GL n k)}

/-- A torus `S` in the maximal torus, and an irreducible solvable group `R` of unipotent elements that commute with `S`, which is stable under all elements that commute with `S`. -/
structure CentralizerData (D : OrbitData Γ) where
  /-- The dimension of the small torus. -/
  q : ℕ
  /-- The small torus. -/
  S : (Fin q → kˣ) →* Γ
  isTorusHom : IsTorusHom (Γ.subtype.comp S)
  mem_range : ∀ s, ∃ t, S s = D.t t
  /-- The unipotent group. -/
  R : Subgroup Γ
  isSolvable : Group.IsSolvable R
  isIrreducible : IsIrreducibleFor (Γ.subtype.comp R.subtype) (Set.univ : Set R)
  commute : ∀ h ∈ R, ∀ s, Commute h (S s)
  conj_mem : ∀ c : Γ, (∀ s, Commute c (S s)) → ∀ h ∈ R, c * h * c⁻¹ ∈ R
  isNilpotent : ∀ h ∈ R, ∃ N : ℕ, ((D.ρ h : Matrix (Fin D.m) (Fin D.m) k) - 1) ^ N = 0

namespace CentralizerData

variable {D : OrbitData Γ} (E : CentralizerData D)

include E in
/-- The maximal torus normalizes `R`. -/
lemma conj_t_mem (t : Fin D.r → kˣ) {h : Γ} (hh : h ∈ E.R) : D.t t * h * (D.t t)⁻¹ ∈ E.R := E.conj_mem _ (fun s ↦ by
  obtain ⟨t', ht'⟩ := E.mem_range s
  rw [ht']
  exact Subtype.ext ((Commute.all t t').map D.τ).eq) h hh

lemma conj_t_mem' (t : Fin D.r → kˣ) {h : Γ} (hh : h ∈ E.R) : (D.t t)⁻¹ * h * D.t t ∈ E.R := by
  have h1 := E.conj_t_mem t⁻¹ hh
  have h2 : D.t t⁻¹ = (D.t t)⁻¹ := Subtype.ext (map_inv D.τ t)
  rwa [h2, inv_inv] at h1

/-- An eigenvalue of a unipotent element is `1`. -/
lemma eq_of_smul {h : Γ} (hh : h ∈ E.R) {y : Fin D.m → k} {c : k} (hc : D.act h y = c • y) : D.act h y = y := by
  by_cases hy : y = 0
  · rw [hy, map_zero]
  obtain ⟨N, hN⟩ := E.isNilpotent h hh
  have hpow (e : ℕ) : ((D.ρ h : Matrix (Fin D.m) (Fin D.m) k) - 1) ^ e *ᵥ y = (c - 1) ^ e • y := by
    induction e with
    | zero => rw [pow_zero, pow_zero, one_mulVec, one_smul]
    | succ e ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, sub_mulVec, one_mulVec, ← D.act_def, hc, pow_succ, mul_smul, sub_smul c 1 y, one_smul]
  have h1 := hpow N
  rw [hN, zero_mulVec] at h1
  rw [hc, sub_eq_zero.mp (eq_zero_of_pow_eq_zero ((smul_eq_zero.mp h1.symm).resolve_right hy)), one_smul]

variable [IsAlgClosed k]

/-- `R` fixes the eigenvectors of the maximal torus in the closed orbit. -/
theorem act_eq_of_isEig {z : Fin D.m → k} (hz : z ∈ D.Z) (hze : D.IsEig z) {h : Γ} (hh : h ∈ E.R) : D.act h z = z := by
  have hinf := IsAlgClosed.instInfinite (K := k)
  have hsolv := E.isSolvable
  by_cases hz0 : z = 0
  · rw [hz0, map_zero]
  -- the closure of the orbit
  let O : Set (Fin D.m → k) := {y | ∃ c : k, c ≠ 0 ∧ ∃ h ∈ E.R, y = c • D.act h z}
  let A : Set (Fin D.m → k) := zeroLocus k (vanishingIdeal k O)
  have hOA : O ⊆ A := zeroLocus_vanishingIdeal_le O
  have hzO : z ∈ O := ⟨1, one_ne_zero, 1, one_mem _, by rw [D.act_one, one_smul]⟩
  have hAcl : MvPolynomial.IsZariskiClosed A := isZariskiClosed_zeroLocus _
  have hAZ : A ⊆ D.Z := D.closed.zeroLocus_subset (by
    rintro _ ⟨c, hc, h, -, rfl⟩
    exact D.smul_mem c hc _ (D.act_mem h hz))
  have hAcone (c : k) (hc : c ≠ 0) (y) (hy : y ∈ A) : c • y ∈ A := by
    have h1 := mulVec_mem_zeroLocus (c • (1 : Matrix (Fin D.m) (Fin D.m) k)) (Z := O) (fun y hy ↦ by
      obtain ⟨c', hc', h, hh, rfl⟩ := hy
      rw [smul_mulVec, one_mulVec, smul_smul]
      exact ⟨c * c', mul_ne_zero hc hc', h, hh, rfl⟩) y hy
    rwa [smul_mulVec, one_mulVec] at h1
  have hAR (g : Γ) (hg : g ∈ E.R) (y) (hy : y ∈ A) : D.act g y ∈ A := mulVec_mem_zeroLocus _ (Z := O) (fun y hy ↦ by
    obtain ⟨c, hc, h, hh, rfl⟩ := hy
    refine ⟨c, hc, g * h, mul_mem hg hh, ?_⟩
    change D.act g (c • D.act h z) = _
    rw [map_smul, D.act_mul]) y hy
  have hAT (t) (y) (hy : y ∈ A) : D.act (D.t t) y ∈ A := mulVec_mem_zeroLocus _ (Z := O) (fun y hy ↦ by
    obtain ⟨c, hc, h, hh, rfl⟩ := hy
    obtain ⟨a, ha⟩ := hze t
    have ha0 : a ≠ 0 := fun h0 ↦ D.act_ne_zero (D.t t) hz0 (by rw [ha, h0, zero_smul])
    refine ⟨c * a, mul_ne_zero hc ha0, _, E.conj_t_mem t hh, ?_⟩
    change D.act (D.t t) (c • D.act h z) = _
    have h1 : D.t t * h * (D.t t)⁻¹ * D.t t = D.t t * h := inv_mul_cancel_right _ _
    rw [mul_smul, ← map_smul _ a, ← ha, ← D.act_mul, h1, map_smul, D.act_mul]) y hy
  have hAform (φ : (Fin D.m → k) →ₗ[k] k) (hφ : ∀ y ∈ O, φ y = 0) (y) (hy : y ∈ A) : φ y = 0 := by
    have h1 : O ⊆ {y | ∀ l ∈ ({φ} : Set ((Fin D.m → k) →ₗ[k] k)), l y = 0} := fun y hy l hl ↦ by
      rw [Set.mem_singleton_iff.mp hl]
      exact hφ y hy
    exact (isZariskiClosed_forms {φ}).zeroLocus_subset h1 hy φ rfl
  -- a point that is fixed by `R`
  let ρR : E.R →* GL (Fin D.m) k := D.ρ.comp E.R.subtype
  have hρR : IsIrreducibleFor ρR (Set.univ : Set E.R) := IsIrreducibleFor.of_entries E.isIrreducible fun i j ↦ comp_mem_regularFunctions (D.isRational i j) E.R.subtype
  obtain ⟨y₁, hy₁, hy₁0, hfix⟩ := exists_fixed_line hρR hAcl hAcone (fun g y hy ↦ hAR g g.2 y hy) ⟨z, hOA hzO, hz0⟩
  have hfix' (h : Γ) (hh : h ∈ E.R) : D.act h y₁ = y₁ := by
    obtain ⟨c, hc⟩ := hfix ⟨h, hh⟩
    exact E.eq_of_smul hh hc
  -- a point that is fixed by `R` and by the maximal torus
  let L : Set ((Fin D.m → k) →ₗ[k] k) := {l | ∃ h ∈ E.R, ∃ i, l = LinearMap.proj i ∘ₗ (D.act h - LinearMap.id)}
  let B : Set (Fin D.m → k) := A ∩ {y | ∀ l ∈ L, l y = 0}
  have hB (y) : y ∈ B ↔ y ∈ A ∧ ∀ h ∈ E.R, D.act h y = y := by
    refine and_congr_right fun _ ↦ ⟨fun H h hh ↦ funext fun i ↦ sub_eq_zero.mp (H _ ⟨h, hh, i, rfl⟩), ?_⟩
    rintro H _ ⟨h, hh, i, rfl⟩
    change D.act h y i - y i = 0
    rw [H h hh, sub_self]
  have hBcl : MvPolynomial.IsZariskiClosed B := hAcl.inter (isZariskiClosed_forms L)
  have hBs : (MonoidHom.range (D.ρ.comp (D.τ.codRestrict Γ D.τ_mem))).IsStableCone ⊥ B :=
    { smul_mem := fun c hc y hy ↦ (hB _).mpr ⟨hAcone c hc y ((hB y).mp hy).1, fun h hh ↦ by rw [map_smul, ((hB y).mp hy).2 h hh]⟩
      mulVec_mem := by
        rintro _ ⟨t, rfl⟩ y hy
        refine (hB _).mpr ⟨hAT t y ((hB y).mp hy).1, fun h hh ↦ ?_⟩
        change D.act h (D.act (D.t t) y) = D.act (D.t t) y
        have h1 : h * D.t t = D.t t * ((D.t t)⁻¹ * h * D.t t) := by group
        rw [← D.act_mul, h1, D.act_mul, ((hB y).mp hy).2 _ (E.conj_t_mem' t hh)]
      add_mem := fun u hu y hy ↦ by
        rw [(Submodule.mem_bot k).mp hu, add_zero]
        exact hy }
  have hτ' : IsTorusHom (D.ρ.comp (D.τ.codRestrict Γ D.τ_mem)) := D.isRational.isTorusHom (τ := D.τ.codRestrict Γ D.τ_mem) D.isTorusHom
  obtain ⟨y, hyB, hy0, d, hd⟩ := hτ'.exists_eigenvector (fun t ↦ MonoidHom.mem_range.mpr ⟨t, rfl⟩) hBcl hBs (x := y₁) ((hB y₁).mpr ⟨hy₁, hfix'⟩)
    (fun h ↦ hy₁0 ((Submodule.mem_bot k).mp h))
  obtain ⟨hyA, hyR⟩ := (hB y).mp hyB
  have hy0' : y ≠ 0 := fun h ↦ hy0 (by rw [h]; exact zero_mem _)
  have hye : D.IsEig y := fun t ↦ ⟨_, hd t⟩
  have hyZ := hAZ hyA
  -- points near `y`
  obtain ⟨y₀, i₀, -, hy₀Z, hi₀, hy₀top, -, -, -, hcen⟩ := D.exists_centralizer
  have hy₀0 : y₀ ≠ 0 := fun h ↦ hi₀ (by rw [h, Pi.zero_apply])
  obtain ⟨w, hw, c₁, hc₁, hyw⟩ := D.exists_norm hyZ hy0' hye hy₀Z hy₀0 (D.isEig_of_forall hy₀top)
  obtain ⟨g, hg, hgz⟩ : ∃ g ∈ E.R, D.act w⁻¹ (D.act g z) i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have h1 := hAform (LinearMap.proj i₀ ∘ₗ D.act w⁻¹) (by
      rintro _ ⟨c, hc, h, hh, rfl⟩
      change D.act w⁻¹ (c • D.act h z) i₀ = 0
      rw [map_smul, Pi.smul_apply, hall h hh, smul_zero]) y hyA
    change D.act w⁻¹ y i₀ = 0 at h1
    rw [hyw, map_smul, D.act_inv_act, Pi.smul_apply, smul_eq_mul] at h1
    exact mul_ne_zero hc₁ hi₀ h1
  let x : Fin D.m → k := D.act w⁻¹ (D.act g z)
  let S' : (Fin E.q → kˣ) →* Γ := (MulAut.conj w⁻¹).toMonoidHom.comp E.S
  have hS'apply (s) : S' s = w⁻¹ * E.S s * w := by
    change w⁻¹ * E.S s * w⁻¹⁻¹ = _
    rw [inv_inv]
  have hS' : IsTorusHom (Γ.subtype.comp S') := by
    have h1 : Γ.subtype.comp S' = (MulAut.conj (w : GL n k)⁻¹).toMonoidHom.comp (Γ.subtype.comp E.S) := rfl
    rw [h1]
    exact E.isTorusHom.conj _
  have hS'τ (s) : ∃ t, S' s = D.t t := by
    obtain ⟨t, ht⟩ := E.mem_range s
    obtain ⟨t', ht'⟩ := (mem_torusNormalizer.mp hw).2 t
    refine ⟨t', Subtype.ext ?_⟩
    rw [hS'apply, ht]
    exact ht'.symm
  obtain ⟨c, hcS, a, ha, hxc⟩ := hcen S' hS' hS'τ x (D.act_mem _ (D.act_mem _ hz)) hgz fun s ↦ by
    obtain ⟨t, ht⟩ := E.mem_range s
    obtain ⟨a, ha⟩ := hze t
    rw [← ht] at ha
    have hO (v) (hv : v ∈ O) : D.act (E.S s) v = a • v := by
      obtain ⟨c', -, h, hh, rfl⟩ := hv
      rw [map_smul, ← D.act_mul, ← (E.commute h hh s).eq, D.act_mul, ha, map_smul, smul_comm]
    have hA (v) (hv : v ∈ A) : D.act (E.S s) v = a • v := funext fun i ↦ by
      have h1 := hAform (LinearMap.proj i ∘ₗ (D.act (E.S s) - a • LinearMap.id)) (fun v hv ↦ by
        change D.act (E.S s) v i - (a • v) i = 0
        rw [hO v hv, sub_self]) v hv
      exact sub_eq_zero.mp h1
    refine ⟨a, ?_, ?_⟩
    · change D.act (S' s) (D.act w⁻¹ (D.act g z)) = a • D.act w⁻¹ (D.act g z)
      rw [hS'apply, D.act_mul, D.act_mul, D.act_act_inv, hA _ (hOA ⟨1, one_ne_zero, g, hg, (one_smul k _).symm⟩), map_smul]
    · have h1 : D.act w y₀ = c₁⁻¹ • y := by rw [hyw, smul_smul, inv_mul_cancel₀ hc₁, one_smul]
      rw [hS'apply, D.act_mul, D.act_mul, h1, map_smul, hA y hyA, smul_comm, ← h1, map_smul, D.act_inv_act]
  -- so `z` is in the orbit of `y`
  let c' : Γ := w * c * w⁻¹
  have hc' (s) : Commute c' (E.S s) := by
    have h1 := (hcS s).map (MulAut.conj w)
    have h2 : MulAut.conj w (S' s) = E.S s := by
      rw [hS'apply, MulAut.conj_apply]
      group
    rw [h2] at h1
    exact h1
  let d' : Γ := g⁻¹ * c'
  have hd' (s) : Commute d' (E.S s) := (E.commute g hg s).inv_left.mul_left (hc' s)
  have hzd : z = (a * c₁⁻¹) • D.act d' y := by
    have h1 : D.act g z = a • D.act (w * c) y₀ := by
      rw [D.act_mul, ← map_smul, ← hxc, D.act_act_inv]
    have h2 : D.act w y₀ = c₁⁻¹ • y := by rw [hyw, smul_smul, inv_mul_cancel₀ hc₁, one_smul]
    have h3 : w * c = c' * w := by
      change w * c = w * c * w⁻¹ * w
      rw [inv_mul_cancel_right]
    have h4 : D.act d' y = D.act g⁻¹ (D.act c' y) := D.act_mul _ _ _
    rw [← D.act_inv_act g z, h1, h3, D.act_mul, h2, h4]
    simp only [map_smul, smul_smul]
  have h1 : d'⁻¹ * h * d' ∈ E.R := by
    have h2 := E.conj_mem d'⁻¹ (fun s ↦ (hd' s).inv_left) h hh
    rwa [inv_inv] at h2
  have h2 : h * d' = d' * (d'⁻¹ * h * d') := by group
  conv_lhs => rw [hzd]
  rw [map_smul, ← D.act_mul, h2, D.act_mul, hyR _ h1, ← hzd]

end CentralizerData

/-- The data for the dual representation. -/
noncomputable def OrbitData.dualData (D : OrbitData Γ) (Z' : Set (Fin D.m → k)) (h1 : MvPolynomial.IsZariskiClosed Z') (h2 : ∀ c : k, c ≠ 0 → ∀ z ∈ Z', c • z ∈ Z')
    (h3 : ∀ g : Γ, ∀ z ∈ Z', (dualRep D.ρ g : Matrix (Fin D.m) (Fin D.m) k) *ᵥ z ∈ Z') (h4 : ∃ z ∈ Z', z ≠ 0)
    (h5 : ∀ x ∈ Z', x ≠ 0 → ∀ y ∈ Z', y ≠ 0 → y ∈ repOrbit (dualRep D.ρ) x) : OrbitData Γ where
  isZariskiClosed := D.isZariskiClosed
  isIrreducibleGroup := D.isIrreducibleGroup
  r := D.r
  τ := D.τ
  isTorusHom := D.isTorusHom
  τ_mem := D.τ_mem
  maximal := D.maximal
  m := D.m
  ρ := dualRep D.ρ
  isRational := D.isRational.dual
  χ i := -D.χ i
  ρ_τ t := by
    have h6 : (⟨D.τ t, D.τ_mem t⟩ : Γ)⁻¹ = ⟨D.τ t⁻¹, D.τ_mem t⁻¹⟩ := Subtype.ext (map_inv D.τ t).symm
    rw [coe_dualRep, h6, D.ρ_τ, diagonal_transpose]
    congr 1
    funext i
    rw [torusWeight_inv]
  Z := Z'
  closed := h1
  smul_mem := h2
  mulVec_mem := h3
  exists_ne := h4
  orbit := h5

/-- The action on the dual representation. -/
def OrbitData.dact (D : OrbitData Γ) (g : Γ) : (Fin D.m → k) →ₗ[k] (Fin D.m → k) := mulVecLin (dualRep D.ρ g : Matrix (Fin D.m) (Fin D.m) k)

lemma OrbitData.dact_mul (D : OrbitData Γ) (g h : Γ) (z : Fin D.m → k) : D.dact (g * h) z = D.dact g (D.dact h z) := by
  change (dualRep D.ρ (g * h) : Matrix (Fin D.m) (Fin D.m) k) *ᵥ z =
    (dualRep D.ρ g : Matrix (Fin D.m) (Fin D.m) k) *ᵥ ((dualRep D.ρ h : Matrix (Fin D.m) (Fin D.m) k) *ᵥ z)
  rw [map_mul, Units.val_mul, mulVec_mulVec]

lemma OrbitData.dact_act_inv (D : OrbitData Γ) (g : Γ) (z : Fin D.m → k) : D.dact g (D.dact g⁻¹ z) = z := by
  rw [← dact_mul, mul_inv_cancel]
  change (dualRep D.ρ 1 : Matrix (Fin D.m) (Fin D.m) k) *ᵥ z = z
  rw [map_one, Units.val_one, one_mulVec]

/-- If a matrix is unipotent, the transpose of its inverse is unipotent. -/
lemma isNilpotent_inv_transpose {m : Type} [Fintype m] [DecidableEq m] (a : GL m k) {N : ℕ} (h : ((a : Matrix m m k) - 1) ^ N = 0) :
    (((a⁻¹ : GL m k) : Matrix m m k)ᵀ - 1) ^ N = 0 := by
  have h1 : ((a⁻¹ : GL m k) : Matrix m m k) - 1 = -((a⁻¹ : GL m k) : Matrix m m k) * ((a : Matrix m m k) - 1) := by
    rw [mul_sub, mul_one, neg_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    abel
  have h2 : Commute (-((a⁻¹ : GL m k) : Matrix m m k)) ((a : Matrix m m k) - 1) := by
    refine Commute.neg_left (Commute.sub_right ?_ (Commute.one_right _))
    exact congrArg Units.val (Commute.inv_left (Commute.refl a)).eq
  have h3 : ((a⁻¹ : GL m k) : Matrix m m k)ᵀ - 1 = (((a⁻¹ : GL m k) : Matrix m m k) - 1)ᵀ := by rw [transpose_sub, transpose_one]
  rw [h3, ← transpose_pow, h1, h2.mul_pow, h, mul_zero, transpose_zero]

namespace CentralizerData

variable {D : OrbitData Γ} (E : CentralizerData D)

/-- The same groups, for the dual representation. -/
noncomputable def dualData (Z' : Set (Fin D.m → k)) (h1 : MvPolynomial.IsZariskiClosed Z') (h2 : ∀ c : k, c ≠ 0 → ∀ z ∈ Z', c • z ∈ Z')
    (h3 : ∀ g : Γ, ∀ z ∈ Z', (dualRep D.ρ g : Matrix (Fin D.m) (Fin D.m) k) *ᵥ z ∈ Z') (h4 : ∃ z ∈ Z', z ≠ 0)
    (h5 : ∀ x ∈ Z', x ≠ 0 → ∀ y ∈ Z', y ≠ 0 → y ∈ repOrbit (dualRep D.ρ) x) : CentralizerData (D.dualData Z' h1 h2 h3 h4 h5) where
  q := E.q
  S := E.S
  isTorusHom := E.isTorusHom
  mem_range := E.mem_range
  R := E.R
  isSolvable := E.isSolvable
  isIrreducible := E.isIrreducible
  commute := E.commute
  conj_mem := E.conj_mem
  isNilpotent h hh := by
    obtain ⟨N, hN⟩ := E.isNilpotent h hh
    refine ⟨N, ?_⟩
    have h6 := isNilpotent_inv_transpose (D.ρ h) hN
    change ((dualRep D.ρ h : Matrix (Fin D.m) (Fin D.m) k) - 1) ^ N = 0
    rw [coe_dualRep, map_inv]
    exact h6

variable [IsAlgClosed k]

/-- The group `R` acts trivially on a simple representation. -/
theorem act_eq (hsimple : ∀ V : Submodule k (Fin D.m → k), (∀ g : Γ, ∀ v ∈ V, D.act g v ∈ V) → V = ⊥ ∨ V = ⊤) {h : Γ} (hh : h ∈ E.R) (v : Fin D.m → k) : D.act h v = v := by
  classical
  have hinf := IsAlgClosed.instInfinite (K := k)
  have hm : Nonempty (Fin D.m) := by
    obtain ⟨z, -, hz⟩ := D.exists_ne
    obtain ⟨i, -⟩ := Function.ne_iff.mp hz
    exact ⟨i⟩
  obtain ⟨Z', h1, h2, h3, h4, h5⟩ := D.isRational.dual.exists_closed_orbit D.isZariskiClosed hm
  let D' := D.dualData Z' h1 h2 h3 h4 h5
  let E' : CentralizerData D' := E.dualData Z' h1 h2 h3 h4 h5
  have hpair (g : Γ) (l v : Fin D.m → k) : D.dact g l ⬝ᵥ D.act g v = l ⬝ᵥ v := dualRep_dotProduct D.ρ g l v
  -- the closed orbit generates the space
  have hspan : Submodule.span k D.Z = ⊤ := by
    refine (hsimple (Submodule.span k D.Z) fun g v hv ↦ ?_).resolve_left fun h0 ↦ ?_
    · induction hv using Submodule.span_induction with
      | mem v hv => exact Submodule.subset_span (D.act_mem g hv)
      | zero => rw [map_zero]; exact zero_mem _
      | add v w _ _ hv hw => rw [map_add]; exact add_mem hv hw
      | smul c v _ hv => rw [map_smul]; exact Submodule.smul_mem _ c hv
    · obtain ⟨z, hz, hz0⟩ := D.exists_ne
      exact hz0 ((Submodule.mem_bot k).mp (h0 ▸ Submodule.subset_span hz))
  obtain ⟨y₀, i₀, e, hy₀Z, hi₀, hy₀top, -, hle, hsep, -⟩ := D.exists_centralizer
  have hy₀0 : y₀ ≠ 0 := fun h ↦ hi₀ (by rw [h, Pi.zero_apply])
  let M (i : Fin D.m) : ℤ := ∑ c, D.χ i c * e c
  have hMle (i) : M i ≤ M i₀ := by
    by_contra hlt
    have h6 : Submodule.span k D.Z ≤ LinearMap.ker (LinearMap.proj i : (Fin D.m → k) →ₗ[k] k) := Submodule.span_le.mpr fun z hz ↦ by
      by_contra hne
      exact hlt (hle z hz i hne)
    rw [hspan] at h6
    have h7 : (LinearMap.proj i : (Fin D.m → k) →ₗ[k] k) (Pi.single i 1) = 0 := h6 (x := Pi.single i 1) trivial
    rw [LinearMap.proj_apply, Pi.single_eq_same] at h7
    exact one_ne_zero h7
  -- an invariant form that is not zero at `y₀`
  obtain ⟨l₀, hl₀, hl₀y⟩ : ∃ l ∈ Z', l ⬝ᵥ y₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    let W : Submodule k (Fin D.m → k) :=
      { carrier := {v | ∀ l ∈ Z', l ⬝ᵥ v = 0}
        add_mem' := fun {v w} hv hw l hl ↦ by rw [dotProduct_add, hv l hl, hw l hl, add_zero]
        zero_mem' := fun l _ ↦ dotProduct_zero l
        smul_mem' := fun c v hv l hl ↦ by rw [dotProduct_smul, hv l hl, smul_zero] }
    rcases hsimple W fun g v hv l hl ↦ by
      have h6 := hv (D.dact g⁻¹ l) (h3 g⁻¹ l hl)
      have h7 := hpair g (D.dact g⁻¹ l) v
      rw [h6, D.dact_act_inv] at h7
      exact h7 with h6 | h6
    · exact hy₀0 ((Submodule.mem_bot k).mp (h6 ▸ (show y₀ ∈ W from hall)))
    · obtain ⟨l, hl, hl0⟩ := h4
      refine hl0 (funext fun i ↦ ?_)
      have h7 : (Pi.single i 1 : Fin D.m → k) ∈ W := h6 ▸ trivial
      have h8 := h7 l hl
      rwa [dotProduct_single, mul_one] at h8
  let b := Pi.basisFun k (Fin D.m)
  have hb (z : Fin D.m → k) (i) : b.repr z i = z i := Pi.basisFun_repr k (Fin D.m) z i
  let l₁ : Fin D.m → k := ∑ i, (if M i = M i₀ then b.repr l₀ i else 0) • b i
  have hl₁i (i) : l₁ i = if M i = M i₀ then l₀ i else 0 := by rw [← hb l₁ i, b.repr_sum_self, hb]
  have hl₁ : l₁ ∈ Z' := by
    let σ (s : kˣ) : GL (Fin D.m) k := dualRep D.ρ (D.t fun c ↦ s⁻¹ ^ e c)
    have hσ (s : kˣ) : (σ s : Matrix (Fin D.m) (Fin D.m) k) = diagonal fun i ↦ ((s ^ M i : kˣ) : k) := by
      refine (D'.ρ_τ fun c ↦ s⁻¹ ^ e c).trans ?_
      congr 1
      funext i
      change ((torusWeight (fun c ↦ s⁻¹ ^ e c) (-D.χ i) : kˣ) : k) = ((s ^ M i : kˣ) : k)
      rw [torusWeight_zpow, inv_zpow, ← zpow_neg]
      congr 2
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun c _ ↦ by
        rw [Pi.neg_apply]
        ring
    refine mem_of_highest_weight b M (σ := σ) (fun s i ↦ ?_) h1 h2 (fun s z hz ↦ h3 _ z hz) hl₀ fun i _ ↦ hMle i
    rw [hσ, Pi.basisFun_apply, diagonal_mulVec_single, mul_one, ← Pi.single_smul, smul_eq_mul, mul_one]
  have hl₁M (i) (hi : l₁ i ≠ 0) : -D.χ i = -D.χ i₀ := by
    rw [hl₁i] at hi
    have h6 : M i = M i₀ := by
      by_contra h7
      exact hi (ite_eq_right h7)
    exact congrArg (fun d ↦ -d) (hsep i i₀ h6)
  have hl₁e : D'.IsEig l₁ := D'.isEig_of_forall (d := -D.χ i₀) hl₁M
  have hl₁y : l₁ ⬝ᵥ y₀ ≠ 0 := by
    have h6 : l₁ ⬝ᵥ y₀ = l₀ ⬝ᵥ y₀ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hl₁i]
      by_cases hi : y₀ i = 0
      · rw [hi, mul_zero, mul_zero]
      · rw [ite_eq_left]
        change ∑ c, D.χ i c * e c = ∑ c, D.χ i₀ c * e c
        rw [hy₀top i hi]
    rwa [h6]
  -- the invariant forms
  let L : Set (Fin D.m → k) := {l | ∀ g ∈ E.R, D.dact g l = l}
  have hLinv (l) (hl : l ∈ L) (g) (hg : g ∈ E.R) (v : Fin D.m → k) : l ⬝ᵥ D.act g v = l ⬝ᵥ v := by
    have h6 := hpair g l v
    rwa [hl g hg] at h6
  have hLeig (y) (hy : y ∈ D.Z) (hy0 : y ≠ 0) (hye : D.IsEig y) : ∃ l ∈ L, l ⬝ᵥ y ≠ 0 := by
    obtain ⟨w, hw, c, hc, hyw⟩ := D.exists_norm hy hy0 hye hy₀Z hy₀0 (D.isEig_of_forall hy₀top)
    have hw' : D'.IsNorm w := hw
    refine ⟨D.dact w l₁, fun g hg ↦ E'.act_eq_of_isEig (D'.act_mem w hl₁) (hw'.act D' hl₁e) hg, ?_⟩
    rw [hyw, dotProduct_smul, hpair]
    exact smul_ne_zero hc hl₁y
  have hLτ (t) (l) (hl : l ∈ L) : D.dact (D.t t)⁻¹ l ∈ L := fun g hg ↦ by
    have h6 : g * (D.t t)⁻¹ = (D.t t)⁻¹ * (D.t t * g * (D.t t)⁻¹) := by group
    rw [← D.dact_mul, h6, D.dact_mul, hl _ (E.conj_t_mem t hg)]
  have hZ₀form (L : Set (Fin D.m → k)) : MvPolynomial.IsZariskiClosed {z : Fin D.m → k | ∀ l ∈ L, l ⬝ᵥ z = 0} := by
    refine Eq.subst (motive := MvPolynomial.IsZariskiClosed) (Set.ext fun z ↦ ?_) (isZariskiClosed_forms (dotForm '' L))
    exact ⟨fun H l hl ↦ H _ ⟨l, hl, rfl⟩, by rintro H _ ⟨l, hl, rfl⟩; exact H l hl⟩
  have hLall (x) (hx : x ∈ D.Z) (hx0 : x ≠ 0) : ∃ l ∈ L, l ⬝ᵥ x ≠ 0 := by
    by_contra hall
    push Not at hall
    let Z₀ : Set (Fin D.m → k) := D.Z ∩ {z | ∀ l ∈ L, l ⬝ᵥ z = 0}
    have hZ₀ : MvPolynomial.IsZariskiClosed Z₀ := D.closed.inter (hZ₀form L)
    have hZ₀s : (MonoidHom.range (D.ρ.comp (D.τ.codRestrict Γ D.τ_mem))).IsStableCone ⊥ Z₀ :=
      { smul_mem := fun c hc z hz ↦ ⟨D.smul_mem c hc z hz.1, fun l hl ↦ by rw [dotProduct_smul, hz.2 l hl, smul_zero]⟩
        mulVec_mem := by
          rintro _ ⟨t, rfl⟩ z hz
          refine ⟨D.mulVec_mem _ z hz.1, fun l hl ↦ ?_⟩
          change l ⬝ᵥ D.act (D.t t) z = 0
          have h6 := hpair (D.t t) (D.dact (D.t t)⁻¹ l) z
          rw [D.dact_act_inv, hz.2 _ (hLτ t l hl)] at h6
          exact h6
        add_mem := fun u hu z hz ↦ by
          rw [(Submodule.mem_bot k).mp hu, add_zero]
          exact hz }
    have hτ' : IsTorusHom (D.ρ.comp (D.τ.codRestrict Γ D.τ_mem)) := D.isRational.isTorusHom (τ := D.τ.codRestrict Γ D.τ_mem) D.isTorusHom
    obtain ⟨y, hy, hy0, d, hd⟩ := hτ'.exists_eigenvector (fun t ↦ MonoidHom.mem_range.mpr ⟨t, rfl⟩) hZ₀ hZ₀s (x := x) ⟨hx, hall⟩ (fun h ↦ hx0 ((Submodule.mem_bot k).mp h))
    obtain ⟨l, hl, hly⟩ := hLeig y hy.1 (fun h ↦ hy0 (by rw [h]; exact zero_mem _)) fun t ↦ ⟨_, hd t⟩
    exact hly (hy.2 l hl)
  -- the orbits are finite
  have hfinal (z) (hz : z ∈ D.Z) : D.act h z = z := by
    by_cases hz0 : z = 0
    · rw [hz0, map_zero]
    obtain ⟨l₂, hl₂, hl₂z⟩ := hLall z hz hz0
    let Y : Set (Fin D.m → k) := D.Z ∩ {y | ∀ l ∈ {l' | ∃ l ∈ L, l' = (l₂ ⬝ᵥ z) • l - (l ⬝ᵥ z) • l₂}, l ⬝ᵥ y = 0}
    have hYmem (y) : y ∈ Y ↔ y ∈ D.Z ∧ ∀ l ∈ L, (l₂ ⬝ᵥ z) * (l ⬝ᵥ y) = (l ⬝ᵥ z) * (l₂ ⬝ᵥ y) := by
      refine and_congr_right fun _ ↦ ⟨fun H l hl ↦ ?_, ?_⟩
      · have h6 := H _ ⟨l, hl, rfl⟩
        rwa [sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, sub_eq_zero] at h6
      · rintro H _ ⟨l, hl, rfl⟩
        rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, H l hl, sub_self]
    have hY : MvPolynomial.IsZariskiClosed Y := D.closed.inter (hZ₀form _)
    have hYcone (c : k) (hc : c ≠ 0) (y) (hy : y ∈ Y) : c • y ∈ Y := (hYmem _).mpr ⟨D.smul_mem c hc y ((hYmem y).mp hy).1, fun l hl ↦ by
      rw [dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_left_comm, ((hYmem y).mp hy).2 l hl, mul_left_comm]⟩
    have hfin := hY.finite_affine_part hYcone (dotForm l₂) fun y hy h0 ↦ by
      by_contra hy0
      obtain ⟨l, hl, hly⟩ := hLall y ((hYmem y).mp hy).1 hy0
      have h6 := ((hYmem y).mp hy).2 l hl
      rw [show l₂ ⬝ᵥ y = 0 from h0, mul_zero] at h6
      exact mul_ne_zero hl₂z hly h6
    have hmem (g : E.R) : (l₂ ⬝ᵥ z)⁻¹ • D.act (g : Γ) z ∈ {y | y ∈ Y ∧ dotForm l₂ y = 1} := by
      refine ⟨hYcone _ (inv_ne_zero hl₂z) _ ((hYmem _).mpr ⟨D.act_mem _ hz, fun l hl ↦ ?_⟩), ?_⟩
      · rw [hLinv l hl g g.2, hLinv l₂ hl₂ g g.2, mul_comm]
      · rw [map_smul, dotForm_apply, hLinv l₂ hl₂ g g.2, smul_eq_mul, inv_mul_cancel₀ hl₂z]
    funext i
    have h7 : (fun g : E.R ↦ D.act (g : Γ) z i) ∈ regularFunctions (Γ.subtype.comp E.R.subtype) :=
      comp_mem_regularFunctions (D.isRational.dual_mulVec_mem (LinearMap.proj i) z) E.R.subtype
    have h8 := E.isIrreducible.eq_of_finite h7 ((hfin.image fun y ↦ (l₂ ⬝ᵥ z) * y i).subset (by
      rintro _ ⟨g, -, rfl⟩
      refine ⟨_, hmem g, ?_⟩
      change (l₂ ⬝ᵥ z) * ((l₂ ⬝ᵥ z)⁻¹ * _) = _
      rw [mul_inv_cancel_left₀ hl₂z])) (x := ⟨h, hh⟩) (y := 1) trivial trivial
    refine Eq.trans h8 ?_
    rw [OneMemClass.coe_one, D.act_one]
  have hv : v ∈ Submodule.span k D.Z := hspan ▸ trivial
  induction hv using Submodule.span_induction with
  | mem v hv => exact hfinal v hv
  | zero => rw [map_zero]
  | add v w _ _ hv hw => rw [map_add, hv, hw]
  | smul c v _ hv => rw [map_smul, hv]

end CentralizerData

end Subgroup
