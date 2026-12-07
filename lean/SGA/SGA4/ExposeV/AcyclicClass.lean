/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.Algebra.Homology.DerivedCategory.AcyclicObjects
import StacksFrontier.CategoryTheory.Sites.Cohomology.Acyclicity.TotallyAcyclicGlobalSections

/-!
# SGA 4, Exposé V, 0.4: a class of objects that computes derived functors

Let `u : A → B` be a left exact additive functor between abelian categories, and let `M` be a class
of objects of `A`. Suppose:

1. every object embeds in an object of `M`;
2. a direct summand of an object of `M` is in `M`;
3. if `0 → X' → X → X'' → 0` is exact and `X'`, `X` are in `M`, then `X''` is in `M`, and `u` keeps
   the sequence exact.

Then every injective object is in `M` (`mem_of_injective`), and `R^q u (X) = 0` for `q > 0` and `X`
in `M` (`isZero_rightDerived_of_mem`).
-/

open CategoryTheory Limits

namespace SGA.SGA4.ExposeV

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]

/-- V.0.4, first part: every injective object is in `M`. -/
theorem mem_of_injective (M : ObjectProperty A) [M.IsClosedUnderIsomorphisms]
    (h₁ : ∀ X : A, ∃ (Y : A) (_ : M Y) (i : X ⟶ Y), Mono i)
    (h₂ : ∀ X Y : A, M (X ⊞ Y) → M X) (I : A) [Injective I] : M I := by
  obtain ⟨Y, hY, i, _⟩ := h₁ I
  -- `I` is a direct summand of `Y`
  let r : Y ⟶ I := Injective.factorThru (𝟙 I) i
  have hr : i ≫ r = 𝟙 I := Injective.comp_factorThru _ _
  let S : ShortComplex A := ShortComplex.mk i (cokernel.π i) (cokernel.condition i)
  have hS : S.Exact := ShortComplex.exact_cokernel i
  have hs : S.Splitting := ShortComplex.Splitting.ofExactOfRetraction S hS r hr inferInstance
  exact h₂ I (cokernel i) (M.prop_of_iso hs.isoBinaryBiproduct hY)

/-- V.0.4, second part: objects of `M` are acyclic for `u`. We assume that `A` has enough injectives
(SGA does too, since it uses the derived functors of `u`). The derived functors on complexes exist
automatically in this case; Lean asks for them as an instance. -/
theorem isZero_rightDerived_of_mem [EnoughInjectives A] [HasDerivedCategory A]
    [HasDerivedCategory B] (u : A ⥤ B) [u.Additive] [PreservesFiniteLimits u]
    [(u.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso A)] (M : ObjectProperty A)
    (h₁ : ∀ X : A, ∃ (Y : A) (_ : M Y) (i : X ⟶ Y), Mono i)
    (h₃ : ∀ S : ShortComplex A, S.ShortExact → M S.X₁ → M S.X₂ →
      M S.X₃ ∧ (S.map u).ShortExact) {X : A} (hX : M X) (q : ℕ) (hq : 0 < q) :
    IsZero ((u.rightDerived q).obj X) :=
  (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived u X).1
    (u.le_rightAcyclic M h₁ h₃ X hX) q hq

end SGA.SGA4.ExposeV
