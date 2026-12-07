/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
import SGA.Foundations.Projective.ConeGrading

/-!
# Homomorphisms from `S` and homomorphisms from `S_(r)`

Let `S` be a graded ring and `r` an element of degree `1`.

* A homomorphism `κ : S_(r) → D` and an element `w` of `D` give a homomorphism
  `S → D`, `s ↦ κ(s / rᵈ) wᵈ` (`HomogeneousLocalization.awayTwist`).
* A homomorphism `Φ : S → D` with `Φ(r)` invertible gives a homomorphism `S_(r) → D`,
  `s / rᵈ ↦ Φ(s) / Φ(r)ᵈ` (`HomogeneousLocalization.awayLift`).
-/

namespace HomogeneousLocalization

open GradedRing

variable {k S D : Type*} [CommRing k] [CommRing S] [Algebra k S] [CommRing D]
  (𝒜 : ℕ → Submodule k S) [GradedAlgebra 𝒜] {r : S} (hr : r ∈ 𝒜 1)

/-- The element `s / rᵈ` of `S_(r)`, for `s` of degree `d` and `r` of degree `1`. -/
noncomputable def awayFrac {d : ℕ} (s : S) (hs : s ∈ 𝒜 d) : Away 𝒜 r :=
  Away.mk 𝒜 hr d s (by simpa using hs)

lemma val_awayFrac {d : ℕ} {s : S} (hs : s ∈ 𝒜 d) :
    (awayFrac 𝒜 hr s hs).val = Localization.mk s (⟨r ^ d, d, rfl⟩ : Submonoid.powers r) :=
  Away.val_mk _ _ _ _ _

lemma awayFrac_surjective (z : Away 𝒜 r) :
    ∃ (d : ℕ) (s : S) (hs : s ∈ 𝒜 d), awayFrac 𝒜 hr s hs = z := by
  obtain ⟨d, s, hs, rfl⟩ := Away.mk_surjective 𝒜 hr z
  exact ⟨d, s, by simpa using hs, rfl⟩

lemma awayFrac_add {d : ℕ} {s t : S} (hs : s ∈ 𝒜 d) (ht : t ∈ 𝒜 d) :
    awayFrac 𝒜 hr (s + t) (add_mem hs ht) = awayFrac 𝒜 hr s hs + awayFrac 𝒜 hr t ht := by
  apply val_injective
  rw [val_add, val_awayFrac, val_awayFrac, val_awayFrac, Localization.add_mk_self]

lemma awayFrac_mul {d e : ℕ} {s t : S} (hs : s ∈ 𝒜 d) (ht : t ∈ 𝒜 e) :
    awayFrac 𝒜 hr (s * t) (SetLike.mul_mem_graded hs ht) =
      awayFrac 𝒜 hr s hs * awayFrac 𝒜 hr t ht := by
  apply val_injective
  rw [val_mul, val_awayFrac, val_awayFrac, val_awayFrac, Localization.mk_mul]
  congr 1
  exact Subtype.ext (pow_add _ _ _)

lemma awayFrac_congr {d : ℕ} {s t : S} (h : s = t) (hs : s ∈ 𝒜 d) (ht : t ∈ 𝒜 d) :
    awayFrac 𝒜 hr s hs = awayFrac 𝒜 hr t ht := by
  subst h
  rfl

lemma awayFrac_zero {d : ℕ} (h : (0 : S) ∈ 𝒜 d) : awayFrac 𝒜 hr 0 h = 0 := by
  apply val_injective
  rw [val_awayFrac, val_zero, Localization.mk_zero]

/-- `(s tⁿ) / rᵉ = (s / rᵈ) (t / r)ⁿ`, for `s` of degree `d`, `t` of degree `1`, `e = d + n`. -/
lemma awayFrac_mul_pow {d n e : ℕ} (he : d + n = e) {s t : S} (hs : s ∈ 𝒜 d) (ht : t ∈ 𝒜 1)
    (h : s * t ^ n ∈ 𝒜 e) :
    awayFrac 𝒜 hr (s * t ^ n) h = awayFrac 𝒜 hr s hs * awayFrac 𝒜 hr t ht ^ n := by
  subst he
  apply val_injective
  rw [val_mul, val_pow, val_awayFrac, val_awayFrac, val_awayFrac, Localization.mk_pow,
    Localization.mk_mul]
  congr 1
  refine Subtype.ext ?_
  simp [pow_add]

lemma awayFrac_one : awayFrac 𝒜 hr 1 (SetLike.one_mem_graded 𝒜) = 1 := by
  apply val_injective
  rw [val_one, val_awayFrac, ← Localization.mk_one]
  congr 1
  exact Subtype.ext (pow_zero _)

lemma awayFrac_self : awayFrac 𝒜 hr r hr = 1 := by
  apply val_injective
  rw [val_one, val_awayFrac]
  have : (⟨r ^ 1, 1, rfl⟩ : Submonoid.powers r) = ⟨r, 1, pow_one r⟩ := Subtype.ext (pow_one r)
  rw [this]
  exact Localization.mk_self (⟨r, 1, pow_one r⟩ : Submonoid.powers r)

/-- The homomorphism `S → D`, `s ↦ κ(s / rᵈ) wᵈ` for `s` of degree `d`. -/
noncomputable def awayTwist (κ : Away 𝒜 r →+* D) (w : D) : S →+* D :=
  liftHom 𝒜 (fun d ↦ AddMonoidHom.mk' (fun s : 𝒜 d ↦ κ (awayFrac 𝒜 hr s.1 s.2) * w ^ d)
      fun s t ↦ by
        rw [← add_mul, ← map_add, ← awayFrac_add]
        rfl)
    (by
      change κ (awayFrac 𝒜 hr 1 _) * w ^ 0 = 1
      rw [awayFrac_one, map_one, pow_zero, one_mul])
    (fun {i j} s t ↦ by
      change κ (awayFrac 𝒜 hr (s.1 * t.1) _) * w ^ (i + j) =
        κ (awayFrac 𝒜 hr s.1 s.2) * w ^ i * (κ (awayFrac 𝒜 hr t.1 t.2) * w ^ j)
      rw [awayFrac_mul 𝒜 hr s.2 t.2, map_mul]
      ring)

lemma awayTwist_apply (κ : Away 𝒜 r →+* D) (w : D) {d : ℕ} {s : S} (hs : s ∈ 𝒜 d) :
    awayTwist 𝒜 hr κ w s = κ (awayFrac 𝒜 hr s hs) * w ^ d :=
  liftHom_apply 𝒜 _ _ _ hs

lemma awayTwist_self (κ : Away 𝒜 r →+* D) (w : D) : awayTwist 𝒜 hr κ w r = w := by
  rw [awayTwist_apply 𝒜 hr κ w hr, awayFrac_self, map_one, one_mul, pow_one]

variable {𝒜} in
/-- The homomorphism `S_(r) → D`, `s / rᵈ ↦ Φ(s) / Φ(r)ᵈ`, for `Φ(r)` invertible. -/
noncomputable def awayLift (Φ : S →+* D) (hu : IsUnit (Φ r)) : Away 𝒜 r →+* D :=
  (IsLocalization.Away.lift (S := Localization.Away r) r hu).comp
    (algebraMap (Away 𝒜 r) (Localization.Away r))

lemma awayLift_awayFrac_mul (Φ : S →+* D) (hu : IsUnit (Φ r)) {d : ℕ} {s : S} (hs : s ∈ 𝒜 d) :
    awayLift Φ hu (awayFrac 𝒜 hr s hs) * Φ r ^ d = Φ s := by
  have h : (awayFrac 𝒜 hr s hs).val * algebraMap S (Localization.Away r) (r ^ d) =
      algebraMap S (Localization.Away r) s := by
    rw [val_awayFrac, ← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
      Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp; ring⟩
  have h' := congrArg (IsLocalization.Away.lift (S := Localization.Away r) r hu) h
  rw [map_mul, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq, map_pow] at h'
  exact h'

variable {T : Type*} [CommRing T] {l : Type*} [CommRing l] [Algebra l T] {ℬ : ℕ → Submodule l T}
  [GradedAlgebra ℬ] (φ : 𝒜 →+*ᵍ ℬ)

lemma awayMap_awayFrac {d : ℕ} {s : S} (hs : s ∈ 𝒜 d) :
    Away.map φ r (awayFrac 𝒜 hr s hs) = awayFrac ℬ (φ.map_mem hr) (φ s) (φ.map_mem hs) :=
  Away.map_mk _ _ _ _ _ _

/-- A homomorphism `Φ : T → D` induces an extension to `T_(φ(r))` of a given `κ : S_(r) → D` if
`Φ ∘ φ` is `s ↦ κ(s / rᵈ) wᵈ`. -/
lemma awayLift_comp_map (κ : Away 𝒜 r →+* D) (w : D) (hw : IsUnit w) (Φ : T →+* D)
    (h : Φ.comp φ.toRingHom = awayTwist 𝒜 hr κ w) :
    ∃ hu : IsUnit (Φ (φ r)), (awayLift (𝒜 := ℬ) Φ hu).comp (Away.map φ r) = κ := by
  have hΦ (s : S) : Φ (φ s) = awayTwist 𝒜 hr κ w s := DFunLike.congr_fun h s
  have hu : Φ (φ r) = w := by rw [hΦ, awayTwist_self]
  subst hu
  refine ⟨hw, ?_⟩
  ext z
  obtain ⟨d, s, hs, rfl⟩ := awayFrac_surjective 𝒜 hr z
  rw [RingHom.comp_apply, awayMap_awayFrac]
  refine (hw.pow d).mul_right_cancel ?_
  rw [← awayTwist_apply 𝒜 hr κ _ hs, ← hΦ]
  exact awayLift_awayFrac_mul ℬ (φ.map_mem hr) Φ hw (φ.map_mem hs)

end HomogeneousLocalization
