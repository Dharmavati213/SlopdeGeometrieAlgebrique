/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeVIII.FinitenessTheorem
import StacksFrontier.AlgebraicGeometry.ProperCoherenceWitness.ChowStalk
import StacksFrontier.RingTheory.CohenMacaulay.Defs

/-!
# SGA 2, Exposé VIII, §3: applications of the finiteness theorem

* VIII.3.1: let `f : X ⟶ S` be proper, `S` locally noetherian, `X` locally immersible in a
  regular scheme, `U ⊆ X` open with inclusion `g`, `F` a coherent `𝒪_U`-module with
  `depth F_x ≥ n` at every `x ∈ U` with `c(x) = 1`. Then `R^p (f ∘ g)_* F` is coherent for
  `p < n`. SGA's proof: `R^q g_* F` is coherent for `q < n` (VIII.2.3, here
  `forall_isCoherent_rightDerived_of_le_depth_of_opens`), `R^p f_*` preserves coherence
  (EGA III 3.2.1, [Stacks, Tag 02O5]), and the Leray spectral sequence
  `R^p f_* R^q g_* F ⇒ R^{p+q}(f ∘ g)_* F`. The statement is `ProperFinitenessStatement`, with
  the degree `0` case proved here (`isCoherent_pushforward_comp_of_le_depth`); it is proved in
  all degrees as `properFinitenessStatement` in `SGA.SGA2.ExposeVIII.ProperFiniteness`, the Leray
  step being the truncated argument `AlgebraicGeometry.isCoherent_rightDerived_comp_of_isProper`
  (`SGA.Foundations.Cohomology.TruncatedLeray`, truncation triangles in the derived category).
* VIII.3.2 (Cohen–Macaulay case): recorded as `CohenMacaulayFinitenessStatement`. Through
  [Stacks, Tag 0BJY] it reduces to `depth F_x = dim F_x` and the dimension formula
  `codim({z}‾, {s}‾) = codim({z}‾, {x}‾) + codim({x}‾, {s}‾)` on the catenary scheme `X`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing TopologicalSpace

namespace SGA.SGA2.ExposeVIII

/-- SGA 2 VIII.3.1 (proved as `properFinitenessStatement` in
`SGA.SGA2.ExposeVIII.ProperFiniteness`): let `S` be locally noetherian, `f : X ⟶ S` proper, `X`
locally immersible in a regular scheme, `U ⊆ X` open with inclusion `g`, `n ≥ 0` and `F` a
coherent `𝒪_U`-module with `depth F_x ≥ n` at every `x ∈ U` with
`codim({x}‾ ∩ (X ∖ U), {x}‾) = 1`. Then `R^p (f ∘ g)_* F` is coherent for every `p < n`. -/
def ProperFinitenessStatement : Prop :=
  ∀ (X S : Scheme.{u}) [IsLocallyNoetherian S] (f : X ⟶ S) [IsProper f],
    X.IsLocallyImmersibleInRegular →
    ∀ (U : X.Opens) (F : U.toScheme.Modules) [F.IsCoherent] (n : ℕ),
      (∀ y : U.toScheme, codimInClosure (U : Set X)ᶜ (U.ι.base y) = 1 →
        (n : ℕ∞) ≤ Module.depth (U.toScheme.presheaf.stalk y)
          (maximalIdeal (U.toScheme.presheaf.stalk y)) (F.presheaf.stalk y)) →
      ∀ p < n, (((Scheme.Modules.pushforward (U.ι ≫ f)).rightDerived p).obj F).IsCoherent

/-- SGA 2 VIII.3.1 in degree `0`: under its hypotheses with `n ≥ 1`, `(f ∘ g)_* F` is
coherent. `g_* F` is coherent by VIII.2.3 and `f_*` preserves coherence ([Stacks, Tag 02O5]). -/
theorem isCoherent_pushforward_comp_of_le_depth {X S : Scheme.{u}} [IsLocallyNoetherian S]
    (f : X ⟶ S) [IsProper f] (hX : X.IsLocallyImmersibleInRegular) (U : X.Opens)
    (F : U.toScheme.Modules) [F.IsCoherent] (n : ℕ) (hn : 1 ≤ n)
    (h : ∀ y : U.toScheme, codimInClosure (U : Set X)ᶜ (U.ι.base y) = 1 →
      (n : ℕ∞) ≤ Module.depth (U.toScheme.presheaf.stalk y)
        (maximalIdeal (U.toScheme.presheaf.stalk y)) (F.presheaf.stalk y)) :
    ((Scheme.Modules.pushforward (U.ι ≫ f)).obj F).IsCoherent := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have h0 := forall_isCoherent_rightDerived_of_le_depth_of_opens U F n hX h 0 hn
  have hg : ((Scheme.Modules.pushforward U.ι).obj F).IsCoherent := by
    have := h0
    exact Stacks.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso
      ((Scheme.Modules.pushforward U.ι).rightDerivedZeroIsoSelf.app F).symm
  have hfg : ((Scheme.Modules.pushforward f).obj
      ((Scheme.Modules.pushforward U.ι).obj F)).IsCoherent :=
    AlgebraicGeometry.ProperCoherenceWitness.isCoherent_pushforward f _
  have : ((Scheme.Modules.pushforward U.ι ⋙ Scheme.Modules.pushforward f).obj F).IsCoherent :=
    hfg
  exact Stacks.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso
    ((Scheme.Modules.pushforwardComp U.ι f).app F).symm

/-- SGA 2 VIII.3.2 (proved as `cohenMacaulayFinitenessStatement` in
`SGA.SGA2.ExposeVIII.CohenMacaulay`): let `X` be locally noetherian and locally immersible in a
regular scheme, `U ⊆ X` open with inclusion `i`, `n ≥ 0` and `F` a coherent Cohen–Macaulay
`𝒪_U`-module (`depth F_x = dim F_x` at every `x ∈ Supp F`). The following are equivalent:
(a) `R^p i_* F` is coherent for every `p < n`;
(b) for every irreducible component `S'` of the closure of `Supp F` in `X`,
`codim(S' ∩ (X ∖ U), S') > n`.
Here `S'` is given by its generic point `s`, and `codim(S' ∩ (X ∖ U), S') = c(s)` is
`codimInClosure`. -/
def CohenMacaulayFinitenessStatement : Prop :=
  ∀ (X : Scheme.{u}) [IsLocallyNoetherian X], X.IsLocallyImmersibleInRegular →
    ∀ (U : X.Opens) (F : U.toScheme.Modules) [F.IsCoherent] (n : ℕ),
      (∀ x ∈ SheafOfModules.supp F, Module.IsCohenMacaulayAtMaximalIdeal
        (U.toScheme.presheaf.stalk x) (F.presheaf.stalk x)) →
      ((∀ p < n, (((Scheme.Modules.pushforward U.ι).rightDerived p).obj F).IsCoherent) ↔
        ∀ S' ∈ irreducibleComponents (closure (U.ι.base '' SheafOfModules.supp F)),
          ∀ s : X, IsGenericPoint s S' → (n : ℕ∞) < codimInClosure (U : Set X)ᶜ s)

end SGA.SGA2.ExposeVIII
