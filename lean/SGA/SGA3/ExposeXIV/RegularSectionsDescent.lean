/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXIV.RegularSectionsCartan
import SGA.SGA3.ExposeXIV.CartanSubalgebrasDescent


/-!
# SGA 3, Exposé XIV, 2.5: regular sections are local for the fpqc topology

* `lieSubalgebraBaseChange_nil`: `A' ⊗ Nil(a, L) = Nil(1 ⊗ a, A' ⊗ L)` for `A'` flat over `A`
  (the kernels of the powers of `ad(a)` commute with flat base change).
* `isRegularSection_of_baseChange`: for `L` finite projective and `A → A'` faithfully flat, if
  `1 ⊗ a` is a regular section of `A' ⊗ L`, then `a` is one of `L`. The Cartan subalgebra through
  `1 ⊗ a` is `Nil(1 ⊗ a) = A' ⊗ Nil(a)` (2.6), and Cartan subalgebras descend
  (`isCartanSubalgebra_of_baseChange`).
-/

universe u

open TensorProduct

namespace SGA.SGA3.ExposeXIV

variable {A : Type u} [CommRing A] {L : Type u} [LieRing L] [LieAlgebra A L]

/-- The formation of `Nil(a, L)` commutes with flat base change. -/
theorem lieSubalgebraBaseChange_nil (A' : Type u) [CommRing A'] [Algebra A A'] [Module.Flat A A']
    (a : L) : lieSubalgebraBaseChange A' (ExposeXIII.nil A a) =
      ExposeXIII.nil A' ((1 : A') ⊗ₜ[A] a) := by
  have hadK : (LieAlgebra.ad A L a).baseChange A' =
      LieAlgebra.ad A' (A' ⊗[A] L) ((1 : A') ⊗ₜ[A] a) :=
    (LieModule.toEnd_baseChange (R := A) (A := A') (L := L) (M := L) a).symm
  apply LieSubalgebra.toSubmodule_injective
  ext z
  rw [toSubmodule_lieSubalgebraBaseChange, LieSubalgebra.mem_toSubmodule,
    ExposeXIII.mem_nil_iff]
  constructor
  · intro hz
    rw [Submodule.baseChange_eq_span] at hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨x, hx, rfl⟩ := hz
      obtain ⟨n, hn⟩ := (ExposeXIII.mem_nil_iff A a x).1 hx
      refine ⟨n, ?_⟩
      rw [← hadK, ← LinearMap.baseChange_pow]
      simp [hn]
    | zero => exact ⟨0, rfl⟩
    | add x y _ _ hx hy =>
      obtain ⟨n, hn⟩ := hx
      obtain ⟨m, hm⟩ := hy
      refine ⟨n + m, ?_⟩
      have h1 : ((LieAlgebra.ad A' (A' ⊗[A] L) ((1 : A') ⊗ₜ[A] a)) ^ (n + m)) x = 0 := by
        rw [add_comm, pow_add, Module.End.mul_apply, hn, map_zero]
      have h2 : ((LieAlgebra.ad A' (A' ⊗[A] L) ((1 : A') ⊗ₜ[A] a)) ^ (n + m)) y = 0 := by
        rw [pow_add, Module.End.mul_apply, hm, map_zero]
      rw [map_add, h1, h2, add_zero]
    | smul c x _ hx =>
      obtain ⟨n, hn⟩ := hx
      exact ⟨n, by rw [map_smul, hn, smul_zero]⟩
  · rintro ⟨n, hn⟩
    rw [← hadK, ← LinearMap.baseChange_pow] at hn
    have hex := Module.Flat.lTensor_exact A'
      (LinearMap.exact_subtype_ker_map ((LieAlgebra.ad A L a) ^ n))
    obtain ⟨w, hw⟩ := (hex z).1 hn
    rw [← hw]
    clear hw
    have hle : LinearMap.ker ((LieAlgebra.ad A L a) ^ n) ≤ (ExposeXIII.nil A a).toSubmodule :=
      fun x hx ↦ (ExposeXIII.mem_nil_iff A a x).2 ⟨n, hx⟩
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | tmul t x =>
      rw [LinearMap.lTensor_tmul]
      exact Submodule.tmul_mem_baseChange_of_mem t (hle x.2)

variable [Module.Finite A L] [Module.Projective A L]

/-- **XIV 2.5**, regular sections are local for the fpqc topology: if `A → A'` is faithfully flat
and `1 ⊗ a` is a regular section of `A' ⊗ L`, then `a` is a regular section of `L`. -/
theorem isRegularSection_of_baseChange (A' : Type u) [CommRing A'] [Algebra A A']
    [Module.FaithfullyFlat A A'] {a : L} (h : IsRegularSection A' ((1 : A') ⊗ₜ[A] a)) :
    IsRegularSection A a := by
  obtain ⟨hq', D', hD', haD'⟩ := h
  have hq : IsQuasiRegular A a := (isQuasiRegular_baseChange_iff_of_faithfullyFlat A' a).1 hq'
  have hD'nil := eq_nil_of_isCartanSubalgebra hq' hD' haD'
  rw [← lieSubalgebraBaseChange_nil] at hD'nil
  rw [hD'nil] at hD'
  exact ⟨hq, ExposeXIII.nil A a, isCartanSubalgebra_of_baseChange A' hD',
    (ExposeXIII.mem_nil_iff _ _ _).2 ⟨1, by simp⟩⟩

end SGA.SGA3.ExposeXIV
