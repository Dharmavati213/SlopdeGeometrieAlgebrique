/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Cohomology.FormalFunctions
import SGA.Foundations.Dimension.CodimDepth
import StacksFrontier.RingTheory.AdicCompletion.TateModule.FiniteComplete

/-!
# SGA 2, Exposé IX, 1.1–1.4: the comparison theorem (statements)

SGA 2 IX.1.1 generalizes the theorem on formal functions (EGA III 4.1.5) to a separated morphism
of finite type `f : X ⟶ X'`, `X'` locally noetherian, replacing properness by the finiteness of
the graded modules `⊕_k Rⁱf_*(Jᵏ F)` over the Rees algebra `⊕_k I'ᵏ` for `i = n − 1, n`.
IX.1.2–1.4 give cases where that hypothesis holds.

The statements are recorded here over an affine base `X' = Spec A` (SGA reduces to that case as
in EGA III 4.1.8), in the vocabulary of `SGA.Foundations.Cohomology` (`Scheme.Modules.H`,
`Scheme.Modules.formalLimit` = `lim_k Hⁱ(X, M/I^{k+1}M)`, the Rees module
`CohomologyAux.reesSheaf`, whose cohomology is `⊕_k Hⁱ(X, Iᵏ M)` as a module over
`reesAlgebra I`). Only the maps `φ_i : Hⁱ(X, M)^ → lim_k Hⁱ(X, M_k)` (and `φ'_i`) are stated:
the maps `ρ_i`, `ψ_i` involve the cohomology of the formal completion `X̂`, which is not
formalized. The degree-zero case of IX.1.4 for a local ring (IX.1.5) is proved, in the Stacks
Project's vocabulary, in `SGA.SGA2.ExposeIX.Comparison`.

* `ComparisonTheoremStatement`: IX.1.1 (φ side), proved as `comparisonTheoremStatement` in
  `SGA.SGA2.ExposeIX.ComparisonTheorem`;
* `ReesFinitenessOfRegularStatement`: IX.1.2, proved as `reesFinitenessOfRegularStatement`
  (same file);
* `CompleteBaseComparisonStatement`: IX.1.3, and `completeBaseComparisonStatement_of`: IX.1.3
  follows from IX.1.1 (a finite module over a complete noetherian ring is complete); proved as
  `completeBaseComparisonStatement`;
* `ComplementComparisonStatement`: IX.1.4, proved as `complementComparisonStatement` in
  `SGA.SGA2.ExposeIX.ComplementComparison` (the finiteness of `Hⁱ(U, M)` comes from SGA 2 VIII.2.3,
  proved for the Stacks Project's cohomology, through the comparison
  `SGA.Foundations.Cohomology.ModulesRightDerived` of `Scheme.Modules.H` with it).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing TopologicalSpace

namespace SGA.SGA2.ExposeIX

/-- The hypothesis of SGA 2 IX.1.1 in degree `q`, over an affine base: the graded module
`⊕_k H^q(X, Iᵏ M)` is of finite type over the Rees algebra `⊕_k Iᵏ`. It is the cohomology of the
Rees module `⊕_k Iᵏ M tᵏ` on `X ×_A Spec (⊕ Iᵏ tᵏ)` (`CohomologyAux.reesSheaf`; cohomology commutes
with the direct sum, EGA III 3.3.1). -/
def ReesFinite {A : CommRingCat.{u}} (I : Ideal A) {X : Scheme.{u}} (f : X ⟶ Spec A)
    (M : X.Modules) (q : ℕ) : Prop :=
  letI := (CohomologyAux.reesSheaf I f M).moduleOver (CohomologyAux.reesSnd I f) q ⊤
  Module.Finite (reesAlgebra I) ((CohomologyAux.reesSheaf I f M).H q)

/-- **SGA 2 IX.1.1** (proved as `comparisonTheoremStatement`), over an affine base and for the
maps `φ_i`. Let `A` be a
noetherian ring, `I ⊆ A` an ideal, `f : X ⟶ Spec A` separated of finite type, `M` a coherent
`𝒪_X`-module and `m ≥ 0` (SGA's `n` is `m + 1`). Suppose that `⊕_k H^q(X, Iᵏ M)` is of finite
type over `⊕_k Iᵏ` for `q = m, m + 1`. Then:
0. `H^m(X, M)` and `H^{m+1}(X, M)` are finite `A`-modules (so `r_m`, `r_{m+1}` are isomorphisms);
1. `φ_m : H^m(X, M)^ → lim_k H^m(X, M/I^{k+1}M)` is an isomorphism (extending the canonical map);
2. `φ_{m+1}` is injective;
3. the systems `k ↦ H^q(X, M/I^{k+1}M)`, `q = m − 1, m`, satisfy the uniform Mittag-Leffler
   condition.

Compared with SGA: the base is affine; the maps `ρ_i`, `ψ_i` (cohomology of `X̂`) and the
`I`-goodness of the filtrations (used in the proof of 1. and 2.) are not stated. -/
def ComparisonTheoremStatement : Prop :=
  ∀ (A : CommRingCat.{u}) [IsNoetherianRing A] (I : Ideal A) (X : Scheme.{u}) (f : X ⟶ Spec A)
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] (M : X.Modules) [M.IsCoherent]
    (m : ℕ), ReesFinite I f M m → ReesFinite I f M (m + 1) →
    ((letI := M.moduleOver f m ⊤; Module.Finite A (M.H m)) ∧
      (letI := M.moduleOver f (m + 1) ⊤; Module.Finite A (M.H (m + 1)))) ∧
    (letI := M.moduleOver f m ⊤
     letI := Module.compHom (M.formalLimit f I m) f.specStructureRingHom
     ∃ e : AdicCompletion I (M.H m) ≃ₗ[A] M.formalLimit f I m,
       ∀ x, e (AdicCompletion.of I (M.H m) x) = M.toFormalLimit f I m x) ∧
    (letI := M.moduleOver f (m + 1) ⊤
     letI := Module.compHom (M.formalLimit f I (m + 1)) f.specStructureRingHom
     ∃ φ : AdicCompletion I (M.H (m + 1)) →ₗ[A] M.formalLimit f I (m + 1),
       Function.Injective φ ∧
         ∀ x, φ (AdicCompletion.of I (M.H (m + 1)) x) = M.toFormalLimit f I (m + 1) x) ∧
    (∀ q : ℕ, q + 1 = m ∨ q = m → ∃ c : ℕ, ∀ p p' : ℕ, ∀ h : p + c ≤ p',
      LinearMap.range (Scheme.Modules.H'.map
          (CohomologyAux.quotMap I f M ((Nat.le_add_right p c).trans h)) q ⊤) =
        LinearMap.range
          (Scheme.Modules.H'.map (CohomologyAux.quotMap I f M (Nat.le_add_right p c)) q ⊤))

/-- **SGA 2 IX.1.2** (proved as `reesFinitenessOfRegularStatement`), over an affine base: let
`I = (t)` and suppose that `t` is `M`-regular (the homothety `t` of `M` is a monomorphism) and
that `H^q(X, M)` is a finite `A`-module. Then `⊕_k H^q(X, tᵏ M)` is of finite type over the Rees
algebra, i.e. the hypothesis of IX.1.1 holds in degree `q` (SGA: `tᵏ : M ≅ tᵏ M` makes it
`H^q(X, M) ⊗ A[T]`). -/
def ReesFinitenessOfRegularStatement : Prop :=
  ∀ (A : CommRingCat.{u}) [IsNoetherianRing A] (t : A) (X : Scheme.{u}) (f : X ⟶ Spec A)
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] (M : X.Modules) [M.IsCoherent]
    (q : ℕ), Mono (M.smulEnd (f.specStructureRingHom t)) →
    (letI := M.moduleOver f q ⊤; Module.Finite A (M.H q)) → ReesFinite (Ideal.span {t}) f M q

/-- **SGA 2 IX.1.3** (proved as `completeBaseComparisonStatement`), over an affine base: if
moreover `A` is `I`-adically complete, the canonical map
`φ'_{m} : H^m(X, M) → lim_k H^m(X, M/I^{k+1}M)` is bijective.
(SGA also identifies both sides with `H^m(X̂, M̂)`; the cohomology of `X̂` is not formalized.) -/
def CompleteBaseComparisonStatement : Prop :=
  ∀ (A : CommRingCat.{u}) [IsNoetherianRing A] (I : Ideal A) [IsAdicComplete I A]
    (X : Scheme.{u}) (f : X ⟶ Spec A) [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    (M : X.Modules) [M.IsCoherent] (m : ℕ), ReesFinite I f M m → ReesFinite I f M (m + 1) →
    Function.Bijective (M.toFormalLimit f I m)

/-- SGA 2 IX.1.3 from IX.1.1: `H^m(X, M)` is a finite module over the `I`-adically complete
noetherian ring `A`, hence equal to its completion
(`AdicCompletion.isAdicComplete_of_finite_of_isNoetherianRing`). -/
theorem completeBaseComparisonStatement_of (h : ComparisonTheoremStatement.{u}) :
    CompleteBaseComparisonStatement.{u} := by
  intro A _ I _ X f _ _ _ M _ m h₀ h₁
  obtain ⟨⟨hfin, -⟩, ⟨e, he⟩, -, -⟩ := h A I X f M m h₀ h₁
  let _ := M.moduleOver f m ⊤
  let _ := Module.compHom (M.formalLimit f I m) f.specStructureRingHom
  have : Module.Finite A (M.H m) := hfin
  have : IsAdicComplete I (M.H m) :=
    AdicCompletion.isAdicComplete_of_finite_of_isNoetherianRing I (M.H m)
  have hfun : ⇑(M.toFormalLimit f I m) = e ∘ AdicCompletion.of I (M.H m) :=
    funext fun x ↦ (he x).symm
  rw [hfun]
  exact e.bijective.comp (AdicCompletion.of_bijective I (M.H m))

/-- **SGA 2 IX.1.4** (proved as `complementComparisonStatement` in
`SGA.SGA2.ExposeIX.ComplementComparison`). Let `A` be a noetherian ring, complete and separated for
the `t`-adic topology and a quotient of a regular ring, `T ⊆ Spec A` closed with complement `U`
(SGA's `X`), and `M` a coherent `𝒪_U`-module such that
a) `t` is `M`-regular;
b) `depth M_y ≥ n + 1` at every `y ∈ U` with `codim({y}‾ ∩ T, {y}‾) = 1` (SGA's `prof_{T'} ≥ n+1`).
Then `φ'_i : Hⁱ(U, M) → lim_k Hⁱ(U, M/t^{k+1}M)` is bijective for `i < n` and injective for
`i = n`.

Compared with SGA: the maps `ρ'_i`, `ψ_i` (cohomology of the completion `Û`) and the assertion
"`ψ_n` is an isomorphism" are not stated. -/
def ComplementComparisonStatement : Prop :=
  ∀ (A : Type u) [CommRing A] [IsNoetherianRing A] (t : A) [IsAdicComplete (Ideal.span {t}) A],
    (∃ (R : Type u) (_ : CommRing R) (_ : IsRegularRing R) (π : R →+* A),
      Function.Surjective π) →
    ∀ (U : (Spec (.of A)).Opens) (M : U.toScheme.Modules) [M.IsCoherent] (n : ℕ),
      Mono (M.smulEnd (U.ι.specStructureRingHom t)) →
      (∀ y : U.toScheme, codimInClosure (U : Set (Spec (.of A)))ᶜ (U.ι y) = 1 →
        ((n + 1 : ℕ) : ℕ∞) ≤ Module.depth (U.toScheme.presheaf.stalk y)
          (maximalIdeal (U.toScheme.presheaf.stalk y)) (M.presheaf.stalk y)) →
      (∀ i < n, Function.Bijective (M.toFormalLimit U.ι (Ideal.span {t}) i)) ∧
        Function.Injective (M.toFormalLimit U.ι (Ideal.span {t}) n)

end SGA.SGA2.ExposeIX
