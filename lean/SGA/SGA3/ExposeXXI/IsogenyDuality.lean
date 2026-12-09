/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXXI.TrivialFactor

/-!
# SGA 3, Exposé XXI, 6.2.3: `K(f)` and `K(ᵗf)` are in duality

Let `f : 𝓡' → 𝓡` be an isogeny, `K(f) = Coker(M' → M)` and `K(ᵗf) = Coker(M^* → M'^*)`. Let
`d = Card K(f)`, so that `d x ∈ f(M')` for every `x ∈ M`, and let `τ : M → M'` be the map with
`f(τ x) = d x`. The pairing is `⟨n', x⟩ = (τ x, n') / d` modulo `ℤ`, for `n' ∈ M'^*`, `x ∈ M`.

* `isogenyPairing`: the induced map `K(ᵗf) → Hom(K(f), ℚ/ℤ)`.
* `isogenyPairing_bijective` (6.2.3): it is bijective.
-/

namespace SGA.SGA3.ExposeXXI

/-- `ℚ / ℤ`, as a `ℤ`-module. -/
abbrev RatModInt : Type := ℚ ⧸ Submodule.span ℤ {(1 : ℚ)}

lemma mk_eq_zero_iff_isInt {q : ℚ} :
    (Submodule.Quotient.mk q : RatModInt) = 0 ↔ ∃ k : ℤ, q = k := by
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [← hk, zsmul_eq_mul, mul_one]⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [hk, zsmul_eq_mul, mul_one]⟩

variable {ι₁ ι₂ M₁ N₁ M₂ N₂ : Type*} [AddCommGroup M₁] [AddCommGroup N₁] [AddCommGroup M₂]
  [AddCommGroup N₂] {P₁ : RootDatum ι₁ M₁ N₁} {P₂ : RootDatum ι₂ M₂ N₂}
  (f : RootPairing.Hom P₁ P₂) (hf : IsIsogeny f)

/-- The order `d` of `K(f)`. -/
noncomputable def isogenyDegree : ℕ := Nat.card (M₂ ⧸ LinearMap.range f.weightMap)

include hf in
lemma isogenyDegree_pos : 0 < isogenyDegree f := by
  have := hf.finite
  exact Nat.card_pos

include hf in
lemma degree_smul_mem_range (x : M₂) :
    (isogenyDegree f : ℤ) • x ∈ LinearMap.range f.weightMap := by
  have := hf.finite
  rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul, natCast_zsmul]
  exact card_nsmul_eq_zero'

/-- The map `τ : M → M'` with `f(τ x) = d x`. -/
noncomputable def isogenyDiv : M₂ →ₗ[ℤ] M₁ :=
  (LinearEquiv.ofInjective f.weightMap hf.injective).symm.toLinearMap ∘ₗ
    LinearMap.codRestrict _ ((isogenyDegree f : ℤ) • LinearMap.id) fun x ↦
      degree_smul_mem_range f hf x

lemma weightMap_isogenyDiv (x : M₂) :
    f.weightMap (isogenyDiv f hf x) = (isogenyDegree f : ℤ) • x := by
  simp [isogenyDiv]

lemma isogenyDiv_weightMap (z : M₁) :
    isogenyDiv f hf (f.weightMap z) = (isogenyDegree f : ℤ) • z :=
  hf.injective (by rw [weightMap_isogenyDiv, map_zsmul])

/-- The form `(n', x) ↦ (τ x, n') / d` modulo `ℤ`. -/
noncomputable def isogenyForm : N₁ →ₗ[ℤ] M₂ →ₗ[ℤ] RatModInt :=
  LinearMap.mk₂ ℤ (fun n x ↦ Submodule.Quotient.mk
      (((P₁.toLinearMap (isogenyDiv f hf x) n : ℤ) : ℚ) / isogenyDegree f))
    (fun n n' x ↦ by
      rw [map_add, Int.cast_add, add_div, Submodule.Quotient.mk_add])
    (fun c n x ↦ by
      rw [map_zsmul, smul_eq_mul, Int.cast_mul, mul_div_assoc, ← zsmul_eq_mul,
        Submodule.Quotient.mk_smul])
    (fun n x x' ↦ by
      rw [map_add, map_add, LinearMap.add_apply, Int.cast_add, add_div, Submodule.Quotient.mk_add])
    (fun c n x ↦ by
      rw [map_zsmul, map_zsmul, LinearMap.smul_apply, smul_eq_mul, Int.cast_mul, mul_div_assoc,
        ← zsmul_eq_mul, Submodule.Quotient.mk_smul])

lemma isogenyForm_apply (n : N₁) (x : M₂) :
    isogenyForm f hf n x = Submodule.Quotient.mk
      (((P₁.toLinearMap (isogenyDiv f hf x) n : ℤ) : ℚ) / isogenyDegree f) := rfl

lemma isogenyForm_weightMap (n : N₁) (z : M₁) : isogenyForm f hf n (f.weightMap z) = 0 := by
  rw [isogenyForm_apply, isogenyDiv_weightMap, map_zsmul, LinearMap.smul_apply, smul_eq_mul,
    Int.cast_mul, Int.cast_natCast, mul_div_cancel_left₀ _ (by exact_mod_cast (isogenyDegree_pos f hf).ne')]
  exact mk_eq_zero_iff_isInt.mpr ⟨_, rfl⟩

lemma isogenyForm_coweightMap (m : N₂) (x : M₂) : isogenyForm f hf (f.coweightMap m) x = 0 := by
  rw [isogenyForm_apply, ← hom_transpose, weightMap_isogenyDiv, map_zsmul, LinearMap.smul_apply,
    smul_eq_mul, Int.cast_mul, Int.cast_natCast,
    mul_div_cancel_left₀ _ (by exact_mod_cast (isogenyDegree_pos f hf).ne')]
  exact mk_eq_zero_iff_isInt.mpr ⟨_, rfl⟩

/-- **XXI.6.2.3**: the pairing `K(ᵗf) → Hom(K(f), ℚ/ℤ)`, `⟨n', x⟩ = (τ x, n') / d` modulo `ℤ`. -/
noncomputable def isogenyPairing :
    (N₁ ⧸ LinearMap.range f.coweightMap) →ₗ[ℤ]
      ((M₂ ⧸ LinearMap.range f.weightMap) →ₗ[ℤ] RatModInt) :=
  (LinearMap.range f.coweightMap).liftQ
    ((LinearMap.range f.weightMap).liftQ (isogenyForm f hf).flip (by
      rintro _ ⟨z, rfl⟩
      exact LinearMap.ext fun n ↦ isogenyForm_weightMap f hf n z)).flip (by
      rintro _ ⟨m, rfl⟩
      refine LinearMap.ext fun x ↦ ?_
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
      exact isogenyForm_coweightMap f hf m x)

lemma isogenyPairing_mk (n : N₁) (x : M₂) :
    isogenyPairing f hf (Submodule.Quotient.mk n) (Submodule.Quotient.mk x) = isogenyForm f hf n x :=
  rfl

/-- **XXI.6.2.3**: the pairing between `K(f)` and `K(ᵗf)` is perfect: `K(ᵗf) → Hom(K(f), ℚ/ℤ)` is
bijective. -/
theorem isogenyPairing_bijective [Module.Free ℤ M₂] : Function.Bijective (isogenyPairing f hf) := by
  have hd : (isogenyDegree f : ℤ) ≠ 0 := by exact_mod_cast (isogenyDegree_pos f hf).ne'
  have hdq : (isogenyDegree f : ℚ) ≠ 0 := by exact_mod_cast (isogenyDegree_pos f hf).ne'
  constructor
  · -- injective: if all values are integers, `n` is the transpose of a form on `M`
    rw [injective_iff_map_eq_zero]
    intro N hN
    obtain ⟨n, rfl⟩ := Submodule.mkQ_surjective _ N
    have hdiv (x : M₂) : (isogenyDegree f : ℤ) ∣ P₁.toLinearMap (isogenyDiv f hf x) n := by
      have h1 := LinearMap.congr_fun hN (Submodule.Quotient.mk x)
      rw [Submodule.mkQ_apply, isogenyPairing_mk, LinearMap.zero_apply, isogenyForm_apply,
        mk_eq_zero_iff_isInt] at h1
      obtain ⟨k, hk⟩ := h1
      rw [div_eq_iff hdq] at hk
      exact ⟨k, by rw [mul_comm]; exact_mod_cast hk⟩
    let l : M₂ →ₗ[ℤ] ℤ :=
      { toFun := fun x ↦ P₁.toLinearMap (isogenyDiv f hf x) n / isogenyDegree f
        map_add' := fun x y ↦ by
          rw [map_add, map_add, LinearMap.add_apply, Int.add_ediv_of_dvd_right (hdiv y)]
        map_smul' := fun c x ↦ by
          rw [map_zsmul, map_zsmul, LinearMap.smul_apply, smul_eq_mul,
            Int.mul_ediv_assoc _ (hdiv x)]
          rfl }
    let m : N₂ := P₂.flip.toPerfPair.symm l
    have hm (x : M₂) : P₂.toLinearMap x m = l x := by
      change P₂.flip.toPerfPair m x = _
      rw [LinearEquiv.apply_symm_apply]
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨m, eq_of_toLinearMap_eq (P := P₁) fun z ↦ ?_⟩
    rw [← hom_transpose, hm]
    change P₁.toLinearMap (isogenyDiv f hf (f.weightMap z)) n / isogenyDegree f = _
    rw [isogenyDiv_weightMap, map_zsmul, LinearMap.smul_apply, smul_eq_mul,
      Int.mul_ediv_cancel_left _ hd]
  · -- surjective: lift a character to a rational form on `M`, using a basis
    intro χ
    let b := Module.Free.chooseBasis ℤ M₂
    have hlift (i : Module.Free.ChooseBasisIndex ℤ M₂) :
        ∃ q : ℚ, (Submodule.Quotient.mk q : RatModInt) = χ (Submodule.Quotient.mk (b i)) :=
      Submodule.mkQ_surjective _ _
    choose c hc using hlift
    let L : M₂ →ₗ[ℤ] ℚ := b.constr ℤ c
    have hL (x : M₂) :
        (Submodule.Quotient.mk (L x) : RatModInt) = χ (Submodule.Quotient.mk x) := by
      have : (Submodule.span ℤ {(1 : ℚ)}).mkQ ∘ₗ L = χ ∘ₗ (LinearMap.range f.weightMap).mkQ :=
        b.ext fun i ↦ by simp [L, hc]
      exact LinearMap.congr_fun this x
    have hint (z : M₁) : L (f.weightMap z) ∈ Submodule.span ℤ {(1 : ℚ)} := by
      rw [← Submodule.Quotient.mk_eq_zero, hL,
        (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self _ z), map_zero]
    let μ : M₁ →ₗ[ℤ] ℤ := (LinearEquiv.toSpanNonzeroSingleton ℤ ℚ 1 one_ne_zero).symm.toLinearMap ∘ₗ
      LinearMap.codRestrict _ (L ∘ₗ f.weightMap) hint
    have hμ (z : M₁) : (μ z : ℚ) = L (f.weightMap z) := by
      have := LinearEquiv.toSpanNonzeroSingleton_symm_apply_smul ℤ ℚ 1 one_ne_zero
        ⟨L (f.weightMap z), hint z⟩
      rw [zsmul_eq_mul, mul_one] at this
      exact this
    let n : N₁ := P₁.flip.toPerfPair.symm μ
    have hn (z : M₁) : P₁.toLinearMap z n = μ z := by
      change P₁.flip.toPerfPair n z = _
      rw [LinearEquiv.apply_symm_apply]
    refine ⟨Submodule.Quotient.mk n, LinearMap.ext fun X ↦ ?_⟩
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ X
    rw [Submodule.mkQ_apply, isogenyPairing_mk, isogenyForm_apply, hn, hμ, weightMap_isogenyDiv,
      map_zsmul, zsmul_eq_mul, Int.cast_natCast, mul_div_cancel_left₀ _ hdq, hL]

end SGA.SGA3.ExposeXXI
