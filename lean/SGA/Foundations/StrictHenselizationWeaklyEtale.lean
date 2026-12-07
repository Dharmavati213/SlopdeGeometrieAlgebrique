/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Flat.EquationalCriterion
import SGA.Foundations.Henselization
import SGA.Foundations.StrictHenselizationFormallyEtale

/-!
# The strict henselization is weakly étale

`IsLocalRing.StrictHenselization R K` is a filtered colimit of localizations of étale `R`-algebras,
so it is weakly étale over `R` (`IsLocalRing.StrictHenselization.weaklyEtale`).
-/

universe u

open IsLocalRing TensorProduct

namespace IsLocalRing.StrictHenselization

variable (R : Type u) [CommRing R] (K : Type u) [Field K] [Algebra R K]

/-- A localization is weakly étale. -/
private lemma weaklyEtale_of_isLocalization_aux {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] (M : Submonoid A) [IsLocalization M B] : Algebra.WeaklyEtale A B where
  flat := IsLocalization.flat B M
  flat_lmul' := by
    let l := Algebra.TensorProduct.lmul' A (S := B)
    let i : B →ₐ[A] B ⊗[A] B := Algebra.TensorProduct.includeLeft
    have hii : i = Algebra.TensorProduct.includeRight := by
      apply AlgHom.coe_ringHom_injective
      apply IsLocalization.ringHom_ext M
      ext a
      simp [i]
    have hl : Function.LeftInverse i l := fun x ↦ by
      induction x with
      | zero => simp
      | tmul x y =>
        have e : (x ⊗ₜ[A] y : B ⊗[A] B) = i x * Algebra.TensorProduct.includeRight y := by
          simp [i]
        rw [e, ← hii, ← map_mul]
        congr 1
        simp [l, i]
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    exact .of_bijective ⟨hl.injective, fun b ↦ ⟨i b, by simp [i]⟩⟩

instance weaklyEtale_stalk (N : EtaleNbhd R K) : Algebra.WeaklyEtale R N.Stalk :=
  have : Algebra.WeaklyEtale N.pair.Ring N.Stalk :=
    weaklyEtale_of_isLocalization_aux N.prime.primeCompl
  .trans R N.pair.Ring N.Stalk

/-- Elements of `A ⊗ A`, for `A` the strict henselization, come from some étale neighbourhood. -/
lemma exists_map_of (z : StrictHenselization R K ⊗[R] StrictHenselization R K) :
    ∃ (N : EtaleNbhd R K) (y : N.Stalk ⊗[R] N.Stalk),
      Algebra.TensorProduct.map (of N) (of N) y = z := by
  induction z with
  | zero => exact ⟨EtaleNbhd.trivial, 0, map_zero _⟩
  | tmul a b =>
    obtain ⟨N₁, a, rfl⟩ := exists_of a
    obtain ⟨N₂, b, rfl⟩ := exists_of b
    obtain ⟨N, h₁, h₂⟩ := exists_ge_ge N₁ N₂
    exact ⟨N, EtaleNbhd.transition N₁ N h₁ a ⊗ₜ EtaleNbhd.transition N₂ N h₂ b, by
      rw [Algebra.TensorProduct.map_tmul, of_transition, of_transition]⟩
  | add x y hx hy =>
    obtain ⟨N₁, x, rfl⟩ := hx
    obtain ⟨N₂, y, rfl⟩ := hy
    obtain ⟨N, h₁, h₂⟩ := exists_ge_ge N₁ N₂
    refine ⟨N, Algebra.TensorProduct.map (EtaleNbhd.transition N₁ N h₁)
      (EtaleNbhd.transition N₁ N h₁) x + Algebra.TensorProduct.map (EtaleNbhd.transition N₂ N h₂)
        (EtaleNbhd.transition N₂ N h₂) y, ?_⟩
    rw [map_add, ← AlgHom.comp_apply, ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp,
      ← Algebra.TensorProduct.map_comp, of_comp_transition, of_comp_transition]

/-- The strict henselization is weakly étale over the ring. -/
instance weaklyEtale : Algebra.WeaklyEtale R (StrictHenselization R K) where
  flat_lmul' := by
    let A := StrictHenselization R K
    let m : A ⊗[R] A →ₐ[R] A := Algebra.TensorProduct.lmul' R (S := A)
    algebraize [m.toRingHom]
    have hm (z : A ⊗[R] A) (a : A) : z • a = m z * a := rfl
    change Module.Flat (A ⊗[R] A) A
    refine Module.Flat.of_forall_isTrivialRelation fun {l f x} hfx ↦ ?_
    -- everything is defined over one étale neighbourhood
    choose N₁ f₁ hf₁ using fun i ↦ exists_map_of R K (f i)
    obtain ⟨N₂, x₂, hx₂⟩ := exists_of_finite x
    obtain ⟨N₃, hN₃⟩ := Finite.exists_le N₁
    obtain ⟨N₄, h₃₄, h₂₄⟩ := exists_ge_ge N₃ N₂
    have h₁₄ (i : Fin l) : N₁ i ≤ N₄ := (hN₃ i).trans h₃₄
    let f₄ : Fin l → N₄.Stalk ⊗[R] N₄.Stalk := fun i ↦
      Algebra.TensorProduct.map (EtaleNbhd.transition _ N₄ (h₁₄ i))
        (EtaleNbhd.transition _ N₄ (h₁₄ i)) (f₁ i)
    let x₄ : Fin l → N₄.Stalk := fun i ↦ EtaleNbhd.transition N₂ N₄ h₂₄ (x₂ i)
    have hf₄ (i : Fin l) : Algebra.TensorProduct.map (of N₄) (of N₄) (f₄ i) = f i := by
      rw [← hf₁ i, ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, of_comp_transition]
    have hx₄ (i : Fin l) : of N₄ (x₄ i) = x i := by rw [of_transition, hx₂]
    have hmul (N : EtaleNbhd R K) (z : N.Stalk ⊗[R] N.Stalk) :
        m (Algebra.TensorProduct.map (of N) (of N) z) =
          of N (Algebra.TensorProduct.lmul' R (S := N.Stalk) z) := by
      rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
      congr 1
      ext <;> simp [m]
    have h0 : of N₄ (∑ i, Algebra.TensorProduct.lmul' R (S := N₄.Stalk) (f₄ i) * x₄ i) = 0 := by
      rw [map_sum, ← hfx]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, ← hmul, hf₄, hx₄, hm]
    obtain ⟨N, h, h'⟩ := (of_eq_zero_iff _).mp h0
    let g := Algebra.TensorProduct.map (EtaleNbhd.transition N₄ N h) (EtaleNbhd.transition N₄ N h)
    have hg (z : N₄.Stalk ⊗[R] N₄.Stalk) : Algebra.TensorProduct.lmul' R (S := N.Stalk) (g z) =
        EtaleNbhd.transition N₄ N h (Algebra.TensorProduct.lmul' R (S := N₄.Stalk) z) := by
      rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
      congr 1
      ext <;> simp [g]
    let mN : N.Stalk ⊗[R] N.Stalk →ₐ[R] N.Stalk := Algebra.TensorProduct.lmul' R (S := N.Stalk)
    let : Algebra (N.Stalk ⊗[R] N.Stalk) N.Stalk := mN.toRingHom.toAlgebra
    have hmN (z : N.Stalk ⊗[R] N.Stalk) (a : N.Stalk) : z • a = mN z * a := rfl
    have : Module.Flat (N.Stalk ⊗[R] N.Stalk) N.Stalk :=
      Algebra.WeaklyEtale.flat_lmul' R N.Stalk
    have hrel : ∑ i, g (f₄ i) • EtaleNbhd.transition N₄ N h (x₄ i) = 0 := by
      rw [← h', map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hmN, map_mul, ← hg]
    obtain ⟨k, a, z, hz, ha⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hrel
    have hgf (i : Fin l) : Algebra.TensorProduct.map (of N) (of N) (g (f₄ i)) = f i := by
      rw [← hf₄ i, ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, of_comp_transition]
    refine ⟨k, fun i j ↦ Algebra.TensorProduct.map (of N) (of N) (a i j), fun j ↦ of N (z j),
      fun i ↦ ?_, fun j ↦ ?_⟩
    · have hz' : EtaleNbhd.transition N₄ N h (x₄ i) = ∑ j, a i j • z j := hz i
      rw [← hx₄ i, ← of_transition h, hz', map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hmN, map_mul, hm, hmul]
    · have ha' : ∑ i, g (f₄ i) * a i j = 0 := ha j
      have := congr_arg (Algebra.TensorProduct.map (of N) (of N)) ha'
      rw [map_sum, map_zero] at this
      rw [← this]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, hgf]

end IsLocalRing.StrictHenselization
