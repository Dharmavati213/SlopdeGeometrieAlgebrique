/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.GAGAProperPoles

/-!
# SGA 1, Exposé XII, 4.4: a function with poles has countably many eigenvalues

Let `X` be proper over `ℂ`, `𝓕` a coherent analytic sheaf on `X^an`, `I` an ideal sheaf on `X` and
`f` a function on the complement of its support. For all constants `c` outside a countable set
(`exists_countable_poleH`):

* a map `(I^n)^an → 𝓕` on which `f` acts as `c` is zero on a smaller power of `I`;
* a class in `H¹(ℋom((I^n)^an, 𝓕))` on which `f` acts as `c` is zero on a smaller power of `I`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry CohomologyAux
open Stacks.AlgebraicGeometry.IdealPowerColimit

namespace SGA.SGA1.ExposeXII

namespace AnalyticGluing

open LocallyRingedSpace Modules

variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [IsProper (X ↘ Spec (.of ℂ))]
  (𝓕 : (analyticSpace X).Modules) {I : X.IdealSheafData}

/-- The restriction of a class to a smaller power of `I`, and more generally along `u`. -/
abbrev resClass {E E' : X.Modules} (u : E' ⟶ E) (q : ℕ)
    (z : (sheafHom ((analytification X).obj E) 𝓕).toAbSheaf.H' q ⊤) :
    (sheafHom ((analytification X).obj E') 𝓕).toAbSheaf.H' q ⊤ :=
  H'.map (sheafHomMap ((analytification X).map u) (𝟙 𝓕)) q ⊤ z

/-- Multiplication of a class by a constant. -/
abbrev cstClass {E : X.Modules} (c : ℂ) (q : ℕ)
    (z : (sheafHom ((analytification X).obj E) 𝓕).toAbSheaf.H' q ⊤) :
    (sheafHom ((analytification X).obj E) 𝓕).toAbSheaf.H' q ⊤ :=
  CategoryTheory.Sheaf.H'.map
    ((sheafHom ((analytification X).obj E) 𝓕).smulHom (anConstHom X c)) q ⊤ z

/-- **Countably many eigenvalues**, for one degree `q`. -/
lemma exists_countable_resClass (q : ℕ)
    (hfin : ∀ n, Module.Finite ℂ ((poleH 𝓕 q).obj (op (idealPow I n))))
    (f : Γ(X, (I.support.compl : X.Opens))) :
    ∃ D : Set ℂ, D.Countable ∧ ∀ c ∉ D, ∀ (n : ℕ)
      (z : (sheafHom ((analytification X).obj (idealPow I n)) 𝓕).toAbSheaf.H' q ⊤),
      (∃ (m : ℕ) (h : n ≤ m) (σ : idealPow I m ⟶ idealPow I n), IsMulBy f σ ∧
        resClass 𝓕 σ q z = cstClass 𝓕 c q (resClass 𝓕 (idealPowMap I h) q z)) →
      ∃ (m : ℕ) (h : n ≤ m), resClass 𝓕 (idealPowMap I h) q z = 0 := by
  have : IsNoetherian X := isNoetherian_of_isProper
  exact exists_countable_forall_eigenvector (poleH 𝓕 q) hfin f

/-- **Countably many eigenvalues.** For all `c` outside a countable set: a map `(I^n)^an → 𝓕`, or a
class in `H¹(ℋom((I^n)^an, 𝓕))`, on which `f` acts as `c`, is zero on a smaller power of `I`. -/
theorem exists_countable_poleH [𝓕.IsFinitePresentation] (f : Γ(X, (I.support.compl : X.Opens))) :
    ∃ D : Set ℂ, D.Countable ∧ ∀ c ∉ D,
      (∀ (n : ℕ) (ψ : (analytification X).obj (idealPow I n) ⟶ 𝓕),
        (∃ (m : ℕ) (h : n ≤ m) (σ : idealPow I m ⟶ idealPow I n), IsMulBy f σ ∧
          (analytification X).map σ ≫ ψ =
            (analytification X).map (idealPowMap I h) ≫ ψ ≫ smulEnd 𝓕 (anConstHom X c)) →
        ∃ (m : ℕ) (h : n ≤ m), (analytification X).map (idealPowMap I h) ≫ ψ = 0) ∧
      ∀ (n : ℕ) (z : (sheafHom ((analytification X).obj (idealPow I n)) 𝓕).toAbSheaf.H' 1 ⊤),
        (∃ (m : ℕ) (h : n ≤ m) (σ : idealPow I m ⟶ idealPow I n), IsMulBy f σ ∧
          resClass 𝓕 σ 1 z = cstClass 𝓕 c 1 (resClass 𝓕 (idealPowMap I h) 1 z)) →
        ∃ (m : ℕ) (h : n ≤ m), resClass 𝓕 (idealPowMap I h) 1 z = 0 := by
  have : IsNoetherian X := isNoetherian_of_isProper
  obtain ⟨D₀, hD₀, h₀⟩ := exists_countable_resClass 𝓕 0 (I := I)
    (fun n ↦ have := isCoherent_idealPow I n; finite_poleH_zero 𝓕 (idealPow I n)) f
  obtain ⟨D₁, hD₁, h₁⟩ := exists_countable_resClass 𝓕 1 (I := I)
    (fun n ↦ have := isCoherent_idealPow I n; finite_poleH_one 𝓕 (idealPow I n)) f
  refine ⟨D₀ ∪ D₁, hD₀.union hD₁, fun c hc ↦ ⟨fun n ψ ⟨m, h, σ, hσ, e⟩ ↦ ?_,
    h₁ c fun h ↦ hc (Or.inr h)⟩⟩
  have hres : ∀ {E E' : X.Modules} (u : E' ⟶ E) (χ : (analytification X).obj E ⟶ 𝓕),
      resClass 𝓕 u 0 (homClass χ) = homClass ((analytification X).map u ≫ χ) := fun u χ ↦ by
    have h := map_homClass ((analytification X).map u) (𝟙 𝓕) χ
    rwa [Category.comp_id] at h
  obtain ⟨k, hk, e₀⟩ := h₀ c (fun h ↦ hc (Or.inl h)) n (homClass ψ) ⟨m, h, σ, hσ, by
    rw [hres, hres, cstClass, smulHom_homClass, e, Category.assoc]⟩
  refine ⟨k, hk, homClass_injective ?_⟩
  rw [← hres, e₀, homClass_zero]

end AnalyticGluing

end SGA.SGA1.ExposeXII
