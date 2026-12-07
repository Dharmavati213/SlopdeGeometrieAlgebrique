/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIX.DescentFinitePresentation
import SGA.SGA1.ExposeIX.DescentPresentationScheme

/-!
# SGA 1, IX.5.3: topologically finitely presented fundamental groups of schemes

`isTopologicallyFP_etaleFundamentalGroup_of_effectiveDescent`: IX.5.3. The group theory is in
`DescentFinitePresentation`, and the presentation of `π₁(S)` (IX.5.1) in
`DescentPresentationScheme`.
-/

universe u

namespace SGA.SGA1.ExposeIX

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

section Scheme

variable {S S' : Scheme.{u}} (g : S' ⟶ S)

/-- **IX.5.3.** Let `g : S' ⟶ S` be an effective descent morphism for étale coverings, with `S`
connected. Suppose that `S'`, `S''` and `S'''` have finitely many connected components, that the
fundamental groups of the components of `S'` are topologically finitely presented and those of the
components of `S''` topologically finitely generated. Then the fundamental group of `S` is
topologically finitely presented. (The fundamental group of a component is taken in SGA's form, see
`isTopologicallyFG_etaleFundamentalGroup_of_effectiveDescent`.) -/
theorem isTopologicallyFP_etaleFundamentalGroup_of_effectiveDescent [ConnectedSpace S]
    [(fetComparison g).IsEquivalence] [Finite (ConnectedComponents S')]
    [Finite (ConnectedComponents ↥(pullback g g))]
    [Finite (ConnectedComponents ↥(pullback (pullback.snd g g) (pullback.fst g g)))]
    (h' : ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s' : Spec (.of Ω) ⟶ S'),
      IsTopologicallyFP (ExposeV.etaleFundamentalGroup Ω s'))
    (h'' : ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s'' : Spec (.of Ω) ⟶ pullback g g),
      ExposeXIII.IsTopologicallyFG (ExposeV.etaleFundamentalGroup Ω s''))
    (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S) :
    IsTopologicallyFP (ExposeV.etaleFundamentalGroup Ω s) := by
  obtain ⟨p'⟩ := ComponentPoints.nonempty S'
  obtain ⟨p''⟩ := ComponentPoints.nonempty (pullback g g)
  obtain ⟨p'''⟩ := ComponentPoints.nonempty (pullback (pullback.snd g g) (pullback.fst g g))
  obtain ⟨P⟩ := nonempty_descentPaths g p' p'' p'''
  have hne : Nonempty S' := nonempty_of_full_fetComparison g
  let s₀ : ConnectedComponents S' := ConnectedComponents.mk hne.some
  let W (s) := (nonempty_descentWalk P s₀ s).some
  have (i : ConnectedComponents S') : T2Space ((P.groupData s₀ W).P i) :=
    inferInstanceAs (T2Space (ExposeV.etaleFundamentalGroup (p'.Ω i) (p'.pt i)))
  have hG := DescentGroupData.isTopologicallyFP_of_isGaloisTypeCompletion
    (isGaloisTypeCompletion_etaleDescentHom P s₀ W) (fun i ↦ h' (p'.Ω i) (p'.pt i))
    (fun k ↦ h'' (p''.Ω k) (p''.pt k))
  obtain ⟨e⟩ := ExposeV.etaleFundamentalGroup.nonempty_continuousMulEquiv (p'.Ω s₀) Ω
    (p'.pt s₀ ≫ g) s
  exact hG.congr e

end Scheme

end SGA.SGA1.ExposeIX
