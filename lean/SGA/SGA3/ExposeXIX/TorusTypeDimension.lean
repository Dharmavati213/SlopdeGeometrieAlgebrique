/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXIX.TorusDimension
import SGA.SGA3.ExposeXIX.TorusFibres
import SGA.SGA3.ExposeVIA.ArtinianNeutralComponent

/-!
# SGA 3, Exposé IX, 1.3–1.4: the type of a torus is `ℤ ^ r`, with `r` the fibre dimension

* `fiberDimension_eq_of_hasType`: a group locally of finite type, of type `ℤ ^ r` at `s`, has a
  fibre of dimension `r` at `s`.
* `IsTorus.exists_hasType_fiberDimension`: a torus has type `ℤ ^ r` at `s`, with `r = dim G_s`.

The dimension of the fibre is Stacks' `fiberDimension`, the Krull dimension of the scheme-theoretic
fibre. It does not change under base change (Stacks 05F8), and `D_k(ℤ ^ r)` has dimension `r`
(`topologicalKrullDim_torusChar`, XIX 1.8).
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits AlgebraicGeometry SGA.SGA3.ExposeIX SGA.SGA3.ExposeXII

namespace SGA.SGA3.ExposeXIX

variable {S : Scheme.{u}} (G : Grp (Over S))

/-- IX 1.4 and 1.3: if `G` is locally of finite type and of type `ℤ ^ r` at `s`, its fibre at `s`
has dimension `r`. The dimension of fibres does not change under base change (Stacks 05F8), and
over a field `k` the group `D_k(ℤ ^ r)` has dimension `r`. -/
theorem fiberDimension_eq_of_hasType [LocallyOfFiniteType G.X.hom] {s : S} {r : ℕ}
    (h : HasType G s (TorusChar.{u} r)) : G.X.hom.fiberDimension s = r := by
  obtain ⟨k, _, x, ⟨a, rfl⟩, ⟨e⟩⟩ := h
  have h1 : G.X.hom.fiberDimension (x a) = (pullback.snd G.X.hom x).fiberDimension a := by
    rw [Scheme.Hom.fiberDimension_pullback_snd]
    rfl
  rw [h1]
  change topologicalKrullDim ((pullback.snd G.X.hom x).fiber a) = r
  rw [IsHomeomorph.topologicalKrullDim_eq _
    (ExposeVIA.isHomeomorph_fiberι_of_isArtinianRing (A := k) _ a)]
  have : IsIso e.hom.hom.hom := inferInstanceAs (IsIso ((Grp.forget _).mapIso e).hom)
  have : IsIso e.hom.hom.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom.hom.hom))
  change topologicalKrullDim ((GroupScheme.baseChange x).obj G).X.left = r
  rw [IsHomeomorph.topologicalKrullDim_eq _ (Scheme.Hom.homeomorph e.hom.hom.hom.left).isHomeomorph]
  exact topologicalKrullDim_torusChar r

/-- **IX 1.3–1.4**: a torus `G` has type `ℤ ^ r` at `s`, with `r` the dimension of the fibre
`G_s`. -/
theorem IsTorus.exists_hasType_fiberDimension (hG : IsTorus G) (s : S) :
    ∃ r : ℕ, HasType G s (TorusChar.{u} r) ∧ G.X.hom.fiberDimension s = r := by
  obtain ⟨U, S', f, r, hs, _, _, _, hM⟩ := hG s
  obtain ⟨y, hy⟩ := f.surjective ⟨s, hs⟩
  have ht : HasType G s (TorusChar.{u} r) := by
    have := IsSplitBy.hasType hM y
    rwa [Scheme.Hom.comp_apply, hy] at this
  have := hG.smooth
  exact ⟨r, ht, fiberDimension_eq_of_hasType G ht⟩

end SGA.SGA3.ExposeXIX
