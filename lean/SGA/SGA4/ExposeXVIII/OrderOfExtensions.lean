/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import Mathlib.Data.ZMod.Basic
import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# A test for isomorphisms between extensions

Let `B` and `B'` be two extensions of `C` by `A` in a triangulated category, where `d` kills `C` and `e`
kills `A`. If there are few maps `A → A` and `B → C`, then every map `B → B'` of order `d e` is an
isomorphism. The example to think of is `0 → ℤ/e → ℤ/de → ℤ/d → 0`.
-/

open CategoryTheory Limits Pretriangulated

namespace SGA.SGA4.ExposeXVIII

section

variable {T : Type*} [Category* T] [Preadditive T]

/-- If `d` kills `C` and `u` is prime to `d`, then multiplication by `u` is an isomorphism of `C`. -/
theorem isIso_nsmul_id_of_coprime {C : T} {d u : ℕ} (hC : d • 𝟙 C = 0) (h : u.Coprime d) :
    IsIso (u • 𝟙 C) := by
  have hz : (d : ℤ) • 𝟙 C = 0 := by rw [natCast_zsmul, hC]
  have hb : (u : ℤ) * u.gcdA d + d * u.gcdB d = 1 := by
    rw [← Nat.gcd_eq_gcd_ab, Nat.Coprime.gcd_eq_one h, Nat.cast_one]
  have key : ((u : ℤ) * u.gcdA d) • 𝟙 C = 𝟙 C := by
    have h1 : ((u : ℤ) * u.gcdA d + d * u.gcdB d) • 𝟙 C = 𝟙 C := by rw [hb, one_smul]
    rw [add_smul, mul_comm (d : ℤ), mul_smul, mul_smul, hz, smul_zero, add_zero, ← mul_smul] at h1
    exact h1
  refine ⟨(u.gcdA d) • 𝟙 C, ?_, ?_⟩
  · rw [← natCast_zsmul, Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp, ← mul_smul, key]
  · rw [← natCast_zsmul, Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp, ← mul_smul,
      mul_comm, key]

variable [HasZeroObject T] [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]

/-- Two extensions of `C` by `A`, where `C` is killed by `d` and `A` by `e`. Suppose that every map
`A → A` is a multiple of the identity, that every map `B → C` is a multiple of `p`, and that `d` factors
as `B → A → B`. Then a map `s : B → B'` of order `d e` is an isomorphism. -/
theorem isIso_of_extension_of_order {A B C B' : T} {i : A ⟶ B} {p : B ⟶ C} {h : C ⟶ A⟦(1 : ℤ)⟧}
    (hT : Triangle.mk i p h ∈ distTriang T) {i' : A ⟶ B'} {p' : B' ⟶ C} {h' : C ⟶ A⟦(1 : ℤ)⟧}
    (hT' : Triangle.mk i' p' h' ∈ distTriang T) {d e : ℕ} (hd : d ≠ 0) (he : e ≠ 0) {r : B ⟶ A}
    (hr : r ≫ i = d • 𝟙 B) (hA : e • 𝟙 A = 0) (hC : d • 𝟙 C = 0)
    (hAA : ∀ a : A ⟶ A, ∃ c : ℕ, a = c • 𝟙 A) (hBC : ∀ b : B ⟶ C, ∃ c : ℕ, b = c • p) {s : B ⟶ B'}
    (hs : ∀ m : ℕ, m • s = 0 → d * e ∣ m) : IsIso s := by
  have hA' : ∀ {X : T} (f : X ⟶ A) (m : ℕ), e ∣ m → m • f = 0 := by
    rintro X f _ ⟨m, rfl⟩
    have : f = f ≫ 𝟙 A := (Category.comp_id f).symm
    rw [this, ← Preadditive.comp_nsmul, mul_comm, mul_smul, hA, smul_zero, comp_zero]
  have hC' : ∀ {X : T} (f : X ⟶ C) (m : ℕ), d ∣ m → m • f = 0 := by
    rintro X f _ ⟨m, rfl⟩
    have : f = f ≫ 𝟙 C := (Category.comp_id f).symm
    rw [this, ← Preadditive.comp_nsmul, mul_comm, mul_smul, hC, smul_zero, comp_zero]
  obtain ⟨u, hu⟩ := hBC (s ≫ p')
  have hud : u.Coprime d := by
    obtain ⟨d₁, hd₁⟩ := Nat.gcd_dvd_right u d
    obtain ⟨u₁, hu₁⟩ := Nat.gcd_dvd_left u d
    have h1 : (d₁ • s) ≫ p' = 0 := by
      rw [Preadditive.nsmul_comp, hu, ← mul_smul]
      exact hC' _ _ ⟨u₁, by rw [hu₁, ← mul_assoc, mul_comm d₁, ← hd₁]⟩
    obtain ⟨y, hy⟩ := Triangle.coyoneda_exact₂ _ hT' (d₁ • s) h1
    have h2 : (e * d₁) • s = 0 := by
      rw [mul_smul]
      refine (congrArg (e • ·) hy).trans ?_
      show e • (y ≫ i') = 0
      rw [← Preadditive.nsmul_comp, hA' y e dvd_rfl, zero_comp]
    have h3 : d ∣ d₁ := by
      have := hs _ h2
      rw [mul_comm e] at this
      exact Nat.dvd_of_mul_dvd_mul_right (Nat.pos_of_ne_zero he) this
    have h4 : d₁ ≠ 0 := by rintro rfl; exact hd (by rw [hd₁, mul_zero])
    have h5 := Nat.le_of_dvd (Nat.pos_of_ne_zero h4) h3
    have h6 : 0 < u.gcd d := Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hd)
    show u.gcd d = 1
    generalize u.gcd d = g at hd₁ h6
    subst hd₁
    by_contra hne
    have : 2 ≤ g := by omega
    have := Nat.mul_le_mul_right d₁ this
    omega
  obtain ⟨a, ha₁, ha₂⟩ := complete_distinguished_triangle_morphism₁ _ _ hT hT' s (u • 𝟙 C) (by
    show p ≫ (u • 𝟙 C) = s ≫ p'
    rw [Preadditive.comp_nsmul, Category.comp_id, hu])
  obtain ⟨c, rfl⟩ := hAA a
  have hce : c.Coprime e := by
    obtain ⟨e₁, he₁⟩ := Nat.gcd_dvd_right c e
    obtain ⟨c₁, hc₁⟩ := Nat.gcd_dvd_left c e
    have h1 : d • s = c • (r ≫ i') := by
      have : r ≫ i ≫ s = r ≫ (c • 𝟙 A) ≫ i' := congrArg (r ≫ ·) ha₁
      rw [← Category.assoc, hr, Preadditive.nsmul_comp, Preadditive.nsmul_comp, Preadditive.comp_nsmul,
        Category.id_comp, Category.id_comp] at this
      exact this
    have h2 : (e₁ * d) • s = 0 := by
      rw [mul_smul, h1, ← mul_smul, ← Preadditive.nsmul_comp, hA' r _ ⟨c₁, by
        rw [hc₁, ← mul_assoc, mul_comm e₁, ← he₁]⟩, zero_comp]
    have h3 : e ∣ e₁ := by
      have := hs _ h2
      rw [mul_comm e₁] at this
      exact Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_ne_zero hd) this
    have h4 : e₁ ≠ 0 := by rintro rfl; exact he (by rw [he₁, mul_zero])
    have h5 := Nat.le_of_dvd (Nat.pos_of_ne_zero h4) h3
    have h6 : 0 < c.gcd e := Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero he)
    show c.gcd e = 1
    generalize c.gcd e = g at he₁ h6
    subst he₁
    by_contra hne
    have : 2 ≤ g := by omega
    have := Nat.mul_le_mul_right e₁ this
    omega
  let φ : Triangle.mk i p h ⟶ Triangle.mk i' p' h' := Triangle.homMk _ _ (c • 𝟙 A) s (u • 𝟙 C) ha₁ (by
    show p ≫ (u • 𝟙 C) = s ≫ p'
    rw [Preadditive.comp_nsmul, Category.comp_id, hu]) ha₂
  exact isIso₂_of_isIso₁₃ φ hT hT' (isIso_nsmul_id_of_coprime hA hce) (isIso_nsmul_id_of_coprime hC hud)

end

end SGA.SGA4.ExposeXVIII
