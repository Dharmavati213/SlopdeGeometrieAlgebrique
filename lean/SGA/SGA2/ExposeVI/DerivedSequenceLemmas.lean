/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeI.RightDerivedFunctorSequence

/-!
# Reading off vanishing and finiteness from a long exact sequence of derived functors

Let `0 → F₁ → F₂ → F₃ → 0` be a sequence of additive functors which is exact on injective objects,
so that `… → RⁿF₁ → RⁿF₂ → RⁿF₃ → Rⁿ⁺¹F₁ → …` is exact (`rightDerivedFunctorSequence_exact`). This
file collects the consequences used for `ℰxt_Z` in SGA 2 VI–VII:

* vanishing of one term from that of its neighbours;
* `ClosedUnderSequences`: properties (quasi-coherent, coherent) which pass to the middle term of a
  five-term exact sequence.
-/

noncomputable section

open CategoryTheory Limits

namespace SGA.SGA2.ExposeVI

set_option backward.isDefEq.respectTransparency false

section FiveTerm

variable {D : Type*} [Category D] [Abelian D]

/-- A property of objects of an abelian category which is closed under isomorphisms, kernels,
cokernels and extensions, and holds for the zero object. -/
structure ClosedUnderSequences (P : D → Prop) : Prop where
  zero : ∀ A, IsZero A → P A
  of_iso : ∀ {A B : D}, (A ≅ B) → P A → P B
  kernel : ∀ {A B : D} (f : A ⟶ B), P A → P B → P (kernel f)
  cokernel : ∀ {A B : D} (f : A ⟶ B), P A → P B → P (cokernel f)
  extension : ∀ {S : ShortComplex D}, S.ShortExact → P S.X₁ → P S.X₃ → P S.X₂

/-- The middle term of a five-term exact sequence has the property if the other four have it. -/
theorem ClosedUnderSequences.mid {P : D → Prop} (hP : ClosedUnderSequences P)
    {A B C E F : D} (a : A ⟶ B) (b : B ⟶ C) (c : C ⟶ E) (d : E ⟶ F)
    (hab : a ≫ b = 0) (hbc : b ≫ c = 0) (hcd : c ≫ d = 0)
    (h₁ : (ShortComplex.mk a b hab).Exact) (h₂ : (ShortComplex.mk b c hbc).Exact)
    (h₃ : (ShortComplex.mk c d hcd).Exact) (hA : P A) (hB : P B) (hE : P E) (hF : P F) : P C := by
  let i : Limits.cokernel a ⟶ C := cokernel.desc a b hab
  let p : C ⟶ Limits.kernel d := kernel.lift d c hcd
  have hi : Mono i := h₁.mono_cokernelDesc
  have hp : Epi p := h₃.epi_kernelLift
  have hzb : b ≫ p = 0 := by
    rw [← cancel_mono (kernel.ι d), Category.assoc, kernel.lift_ι, hbc, zero_comp]
  have hz : i ≫ p = 0 := by
    rw [← cancel_epi (cokernel.π a), ← Category.assoc, cokernel.π_desc, hzb, comp_zero]
  have h₂' : (ShortComplex.mk b p hzb).Exact := by
    let ψ : ShortComplex.mk b p hzb ⟶ ShortComplex.mk b c hbc :=
      { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := kernel.ι d
        comm₁₂ := by simp
        comm₂₃ := by simp [p] }
    have : Epi ψ.τ₁ := inferInstanceAs (Epi (𝟙 B))
    have : IsIso ψ.τ₂ := inferInstanceAs (IsIso (𝟙 C))
    have : Mono ψ.τ₃ := inferInstanceAs (Mono (kernel.ι d))
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono ψ).mpr h₂
  have h₂'' : (ShortComplex.mk i p hz).Exact := by
    let φ : ShortComplex.mk b p hzb ⟶ ShortComplex.mk i p hz :=
      { τ₁ := cokernel.π a, τ₂ := 𝟙 _, τ₃ := 𝟙 _
        comm₁₂ := by simp [i]
        comm₂₃ := by simp }
    have : Epi φ.τ₁ := inferInstanceAs (Epi (cokernel.π a))
    have : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 C))
    have : Mono φ.τ₃ := inferInstanceAs (Mono (𝟙 _))
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mp h₂'
  exact hP.extension (S := ShortComplex.mk i p hz) { exact := h₂'' }
    (hP.cokernel a hA hB) (hP.kernel d hE hF)

end FiveTerm

section Sequence

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  [HasInjectiveResolutions C] (S : ShortComplex (C ⥤ D))
  [S.X₁.Additive] [S.X₂.Additive] [S.X₃.Additive]
  (hS : ∀ (I : C) [Injective I], (S.map ((evaluation C D).obj I)).ShortExact)

include hS in
/-- Exactness at `RⁿF₂`. -/
theorem rightDerived_exact₂ (X : C) (n : ℕ) :
    ∃ w, (ShortComplex.mk ((S.f.rightDerived n).app X) ((S.g.rightDerived n).app X) w).Exact :=
  let h := ExposeI.rightDerivedFunctorSequence_exact₂ S hS X n
  ⟨h.toIsComplex.zero 0, h.exact 0⟩

/-- Exactness at `RⁿF₃`. -/
theorem rightDerived_exact₃ (X : C) (n : ℕ) :
    ∃ w, (ShortComplex.mk ((S.g.rightDerived n).app X)
      ((ExposeI.rightDerivedFunctorBoundary S hS n).app X) w).Exact :=
  let h := ExposeI.rightDerivedFunctorSequence_exact₃ S hS X n
  ⟨h.toIsComplex.zero 0, h.exact 0⟩

/-- Exactness at `Rⁿ⁺¹F₁`. -/
theorem rightDerived_exact₁ (X : C) (n : ℕ) :
    ∃ w, (ShortComplex.mk ((ExposeI.rightDerivedFunctorBoundary S hS n).app X)
      ((S.f.rightDerived (n + 1)).app X) w).Exact :=
  let h := ExposeI.rightDerivedFunctorSequence_exact₁ S hS X n
  ⟨h.toIsComplex.zero 0, h.exact 0⟩

include hS in
/-- If `RⁿF₂ → RⁿF₃` is epi and `Rⁿ⁺¹F₂ = 0`, then `Rⁿ⁺¹F₁ = 0`. -/
theorem isZero_rightDerived_X₁_succ (X : C) (n : ℕ) (he : Epi ((S.g.rightDerived n).app X))
    (h₂ : IsZero ((S.X₂.rightDerived (n + 1)).obj X)) :
    IsZero ((S.X₁.rightDerived (n + 1)).obj X) := by
  obtain ⟨w₃, e₃⟩ := rightDerived_exact₃ S hS X n
  obtain ⟨w₁, e₁⟩ := rightDerived_exact₁ S hS X n
  have hδ : (ExposeI.rightDerivedFunctorBoundary S hS n).app X = 0 := by
    rw [← cancel_epi ((S.g.rightDerived n).app X), w₃, comp_zero]
  exact e₁.isZero_of_both_zeros hδ (h₂.eq_zero_of_tgt _)

include hS in
/-- If `RⁿF₁ = 0` and `RⁿF₃ = 0`, then `RⁿF₂ = 0`. -/
theorem isZero_rightDerived_X₂ (X : C) (n : ℕ) (h₁ : IsZero ((S.X₁.rightDerived n).obj X))
    (h₃ : IsZero ((S.X₃.rightDerived n).obj X)) : IsZero ((S.X₂.rightDerived n).obj X) := by
  obtain ⟨w₂, e₂⟩ := rightDerived_exact₂ S hS X n
  exact e₂.isZero_of_both_zeros (h₁.eq_zero_of_src _) (h₃.eq_zero_of_tgt _)

include hS in
/-- If `RⁿF₂ = 0` and `Rⁿ⁺¹F₁ = 0`, then `RⁿF₃ = 0`. -/
theorem isZero_rightDerived_X₃ (X : C) (n : ℕ) (h₂ : IsZero ((S.X₂.rightDerived n).obj X))
    (h₁ : IsZero ((S.X₁.rightDerived (n + 1)).obj X)) : IsZero ((S.X₃.rightDerived n).obj X) := by
  obtain ⟨w₃, e₃⟩ := rightDerived_exact₃ S hS X n
  exact e₃.isZero_of_both_zeros (h₂.eq_zero_of_src _) (h₁.eq_zero_of_tgt _)

include hS in
/-- If `RⁿF₃ = 0` and `Rⁿ⁺¹F₂ = 0`, then `Rⁿ⁺¹F₁ = 0`. -/
theorem isZero_rightDerived_X₁_succ_of_isZero (X : C) (n : ℕ)
    (h₃ : IsZero ((S.X₃.rightDerived n).obj X))
    (h₂ : IsZero ((S.X₂.rightDerived (n + 1)).obj X)) :
    IsZero ((S.X₁.rightDerived (n + 1)).obj X) := by
  obtain ⟨w₁, e₁⟩ := rightDerived_exact₁ S hS X n
  exact e₁.isZero_of_both_zeros (h₃.eq_zero_of_src _) (h₂.eq_zero_of_tgt _)

include hS in
/-- The property passes to `Rⁿ⁺¹F₁` from `RⁿF₂`, `RⁿF₃`, `Rⁿ⁺¹F₂`, `Rⁿ⁺¹F₃`. -/
theorem ClosedUnderSequences.rightDerived_X₁_succ {P : D → Prop} (hP : ClosedUnderSequences P)
    (X : C) (n : ℕ) (h₂ : P ((S.X₂.rightDerived n).obj X)) (h₃ : P ((S.X₃.rightDerived n).obj X))
    (h₂' : P ((S.X₂.rightDerived (n + 1)).obj X))
    (h₃' : P ((S.X₃.rightDerived (n + 1)).obj X)) : P ((S.X₁.rightDerived (n + 1)).obj X) := by
  obtain ⟨w₃, e₃⟩ := rightDerived_exact₃ S hS X n
  obtain ⟨w₁, e₁⟩ := rightDerived_exact₁ S hS X n
  obtain ⟨w₂, e₂⟩ := rightDerived_exact₂ S hS X (n + 1)
  exact hP.mid _ _ _ _ w₃ w₁ w₂ e₃ e₁ e₂ h₂ h₃ h₂' h₃'

include hS in
/-- The property passes to `Rⁿ⁺¹F₂` from `RⁿF₃`, `Rⁿ⁺¹F₁`, `Rⁿ⁺¹F₃`, `Rⁿ⁺²F₁`. -/
theorem ClosedUnderSequences.rightDerived_X₂_succ {P : D → Prop} (hP : ClosedUnderSequences P)
    (X : C) (n : ℕ) (h₃ : P ((S.X₃.rightDerived n).obj X))
    (h₁ : P ((S.X₁.rightDerived (n + 1)).obj X)) (h₃' : P ((S.X₃.rightDerived (n + 1)).obj X))
    (h₁' : P ((S.X₁.rightDerived (n + 2)).obj X)) : P ((S.X₂.rightDerived (n + 1)).obj X) := by
  obtain ⟨w₁, e₁⟩ := rightDerived_exact₁ S hS X n
  obtain ⟨w₂, e₂⟩ := rightDerived_exact₂ S hS X (n + 1)
  obtain ⟨w₃, e₃⟩ := rightDerived_exact₃ S hS X (n + 1)
  exact hP.mid _ _ _ _ w₁ w₂ w₃ e₁ e₂ e₃ h₃ h₁ h₃' h₁'

end Sequence

end SGA.SGA2.ExposeVI
