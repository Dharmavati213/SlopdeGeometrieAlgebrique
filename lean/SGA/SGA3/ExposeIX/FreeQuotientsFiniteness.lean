/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import SGA.SGA3.ExposeIX.FreeQuotients
import StacksFrontier.AlgebraicGeometry.Descent.MorphismProperty.LocalFiniteness

/-!
# SGA 3, Exposé IX, 2.3 b) and Exposé VIII, 5.7, 5.8: finiteness of quotients by free actions

Let `G` be a group of multiplicative type over `S`, which acts freely on a scheme `X`, affine over `S`, with quotient `q : X ⟶ Y`.

* `locallyOfFinitePresentation_quotientMap`: if `X` is of finite type over `S`, then `q` is of finite presentation.
* IX 2.3 b): `locallyOfFiniteType_quotient`, `locallyOfFinitePresentation_quotient`: if `X` is of finite type (of finite presentation)
  over `S`, then so is `Y`. VIII 5.8 is the case of a diagonalizable group.
* VIII 5.7: `exists_quotient_of_mono_diagonalizable`, a case of IX 2.5.

The proof does not use that a nonempty piece of `X` bounds the type of `G`. The group `G × X` over `X` is a closed subscheme of
`X × X`, so it is of finite type over `X`, so it is of finite presentation. It is the pullback of `q` along `q`.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII GroupScheme

namespace SGA.SGA3.ExposeIX

variable {S : Scheme.{u}} {G : Grp (Over S)} {X Y : Over S} {act : G.X ⊗ X ⟶ X} {q : X ⟶ Y}

/-- If a group `G` of multiplicative type acts freely on `X`, affine and of finite type over `S`, then the quotient map `X ⟶ X / G` is
locally of finite presentation. -/
theorem locallyOfFinitePresentation_quotientMap (hG : IsMultiplicativeType G) (hact : IsAct act) (hf : IsFreeAct act)
    [IsAffineHom X.hom] (hq : IsFpqcCoequalizer act (snd G.X X) q) [LocallyOfFiniteType X.hom] :
    LocallyOfFinitePresentation q.left := by
  have h1 : IsClosedImmersion (lift act (snd G.X X)).left := isClosedImmersion_graph hG hact hf
  have h2 : LocallyOfFiniteType (snd X X).left := inferInstanceAs (LocallyOfFiniteType (pullback.snd X.hom X.hom))
  have h3 : LocallyOfFiniteType (snd G.X X).left := by
    have e : (snd G.X X).left = (lift act (snd G.X X)).left ≫ (snd X X).left := by
      rw [← Over.comp_left, lift_snd]
    rw [e]
    infer_instance
  have h4 : LocallyOfFiniteType ((GroupScheme.baseChange X.hom).obj G).X.hom := h3
  have h5 : LocallyOfFinitePresentation (snd G.X X).left := (hG.baseChange X.hom).locallyOfFinitePresentation
  have := hq.flat
  have := hq.surjective
  have := hq.quasiCompact
  exact MorphismProperty.of_isPullback_of_descendsAlong (P := @LocallyOfFinitePresentation)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) hq.isPullback_left.flip ⟨⟨‹_›, ‹_›⟩, ‹_›⟩ h5

/-- IX.2.3 b) (VIII.5.8 for diagonalizable `G`): if `X` is of finite type over `S`, then so is the quotient `Y = X / G`. (`Y` is affine over
`S`, so "locally of finite type" is the same.) -/
theorem locallyOfFiniteType_quotient (hG : IsMultiplicativeType G) (hact : IsAct act) (hf : IsFreeAct act)
    [IsAffineHom X.hom] (hq : IsFpqcCoequalizer act (snd G.X X) q) [LocallyOfFiniteType X.hom] : LocallyOfFiniteType Y.hom := by
  have h1 := locallyOfFinitePresentation_quotientMap hG hact hf hq
  have := hq.flat
  have := hq.surjective
  have h2 : LocallyOfFiniteType (q.left ≫ Y.hom) := by rwa [Over.w q]
  exact locallyOfFiniteType_of_comp_of_fppf q.left Y.hom

/-- IX.2.3 b) (VIII.5.8 for diagonalizable `G`): if `X` is of finite presentation over `S`, then so is the quotient `Y = X / G`. (`Y` is
affine over `S`, so "locally of finite presentation" is the same.) -/
theorem locallyOfFinitePresentation_quotient (hG : IsMultiplicativeType G) (hact : IsAct act) (hf : IsFreeAct act)
    [IsAffineHom X.hom] (hq : IsFpqcCoequalizer act (snd G.X X) q) [LocallyOfFinitePresentation X.hom] :
    LocallyOfFinitePresentation Y.hom := by
  have h1 := locallyOfFinitePresentation_quotientMap hG hact hf hq
  have := hq.flat
  have := hq.surjective
  have h2 : LocallyOfFinitePresentation (q.left ≫ Y.hom) := by rwa [Over.w q]
  exact locallyOfFinitePresentation_of_comp_of_fppf q.left Y.hom

/-- IX.2.3, a) and b) together: the quotient of an affine `S`-scheme `X` by a free action of a group of multiplicative type exists and is
affine over `S`. It is of finite type (of finite presentation) over `S` if `X` is, and the quotient map is then an fppf quotient. -/
theorem exists_quotient_finiteness (hG : IsMultiplicativeType G) (hact : IsAct act) (hf : IsFreeAct act) [IsAffineHom X.hom] :
    ∃ (Y : Over S) (q : X ⟶ Y), IsAffineHom Y.hom ∧ IsAffineHom q.left ∧ IsFpqcCoequalizer act (snd G.X X) q ∧
      (LocallyOfFiniteType X.hom → LocallyOfFiniteType Y.hom ∧ IsFppfCoequalizer act (snd G.X X) q) ∧
      (LocallyOfFinitePresentation X.hom → LocallyOfFinitePresentation Y.hom) := by
  obtain ⟨Y, q, h1, h2, h3⟩ := exists_quotient_of_isFreeAct hG hact hf
  refine ⟨Y, q, h1, h2, h3, fun h ↦ ⟨locallyOfFiniteType_quotient hG hact hf h3, ?_⟩,
    fun h ↦ locallyOfFinitePresentation_quotient hG hact hf h3⟩
  have := locallyOfFinitePresentation_quotientMap hG hact hf h3
  exact h3.isFppfCoequalizer

/-- VIII.5.7 (a case of IX.2.5): let `u : G ⟶ H` be a monomorphism of group schemes over `S`, with `G` diagonalizable and `H` affine over
`S`. Then `u` is a closed immersion, the quotient `H / G` exists and is affine over `S`, and `H` is a torsor under `G` over `H / G`. By
IX.2.3 b), `H / G` is of finite type (of finite presentation) over `S` if `H` is. -/
theorem exists_quotient_of_mono_diagonalizable (hG : IsDiagonalizable G) {H : Grp (Over S)} [IsAffineHom H.X.hom] (u : G ⟶ H)
    [Mono u.hom.hom] : IsClosedImmersion u.hom.hom.left ∧ ∃ (Y : Over S) (q : H.X ⟶ Y), IsAffineHom Y.hom ∧ IsAffineHom q.left ∧
      IsFpqcCoequalizer (translationAct u) (snd G.X H.X) q :=
  exists_quotient_of_mono_affine (isMultiplicativeType_of_isDiagonalizable hG) u

end SGA.SGA3.ExposeIX
