/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXII.ProperCoherence

/-!
# SGA 2, Exposé XII, 5.8 (i): coherence after every change of base

Let `f : X → S` be proper, `U ⊆ X` open with inclusion `g`, `h = f ∘ g`, and `F` a module on `U`. Suppose that, after every
change of base `S' → S` with `S'` locally noetherian, `Rⁱg'_*F'` is coherent for `i ≤ n`. Then, after every such change of
base, `Rⁱh'_*F'` is coherent for `i ≤ n` (`isCoherent_rightDerived_pushforward_baseChange`).
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace SGA.SGA2.ExposeXII

section BaseChange

variable {X S S' : Scheme.{u}} (f : X ⟶ S) (s : S' ⟶ S) (U : X.Opens)

/-- The inverse image `U'` of `U` in `X' = X ×_S S'`. -/
def openBaseChange : (pullback f s).Opens := pullback.fst f s ⁻¹ᵁ U

/-- The inverse image `F'` on `U'` of a module `F` on `U`. -/
def moduleBaseChange (F : U.toScheme.Modules) : (openBaseChange f s U).toScheme.Modules :=
  (Scheme.Modules.pullback (pullback.fst f s ∣_ U)).obj F

end BaseChange

/-- **XII.5.8 (i)**: let `f : X → S` be proper, `S` locally noetherian, `U ⊆ X` open with inclusion `g`, `h = f ∘ g`, and `F`
a module on `U`. Suppose that, for every `S' → S` with `S'` locally noetherian, `Rⁱg'_*F'` is coherent for `i ≤ n`. Then,
for every such `S'`, `Rⁱh'_*F'` is coherent for `i ≤ n`.

SGA supposes that `F` is quasi-coherent and flat over `S`; this is not needed here. -/
theorem isCoherent_rightDerived_pushforward_baseChange {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] (U : X.Opens)
    (F : U.toScheme.Modules) (n : ℕ)
    (hF : ∀ (S' : Scheme.{u}) [IsLocallyNoetherian S'] (s : S' ⟶ S), ∀ i ≤ n, SheafOfModules.IsCoherent
      (((Scheme.Modules.pushforward (openBaseChange f s U).ι).rightDerived i).obj (moduleBaseChange f s U F)))
    (S' : Scheme.{u}) [IsLocallyNoetherian S'] (s : S' ⟶ S) (i : ℕ) (hi : i ≤ n) :
    SheafOfModules.IsCoherent
      (((Scheme.Modules.pushforward ((openBaseChange f s U).ι ≫ pullback.snd f s)).rightDerived i).obj
        (moduleBaseChange f s U F)) :=
  properCoherenceStatement (pullback f s) S' (pullback.snd f s) (openBaseChange f s U) (moduleBaseChange f s U F) n
    (hF S' s) i hi

end SGA.SGA2.ExposeXII
