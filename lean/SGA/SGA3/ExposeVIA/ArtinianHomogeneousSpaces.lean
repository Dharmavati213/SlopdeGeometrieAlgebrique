/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeVIA.HomogeneousSpaces
import SGA.SGA3.ExposeVIA.ArtinianGroups

/-!
# SGA 3, Exposé VI_A, 2.5.4 (i) over an artinian local ring

Let `A` be an artinian local ring, `G` a group scheme locally of finite type over `A` acting on `X`
locally of finite type, with `G × X ⟶ X × X`, `(g, x) ↦ (g x, x)` surjective. The connected
components of `X` are irreducible and quasi-compact
(`isIrreducible_isCompact_connectedComponent_of_action_of_isArtinianRing`): the base change to the
residue field `k` satisfies the same hypotheses, the case of a field is `HomogeneousSpaces`, and
`X ⊗_A k ⟶ X` is a homeomorphism (`isHomeomorph_pullback_fst_residue`).

The dimensions in 2.5.4 are not done.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.GroupScheme IsLocalRing
open MonoidalCategory CartesianMonoidalCategory MonObj

namespace SGA.SGA3.ExposeVIA

variable {A : Type u} [CommRing A] [IsArtinianRing A] [IsLocalRing A]
  {G X : Over (Spec (.of A))} [GrpObj G] [ModObj G X] [LocallyOfFiniteType G.hom]
  [LocallyOfFiniteType X.hom]

variable (G) in
/-- **VI_A 2.5.4 (i)**, over an artinian local ring: let `G` be a group scheme locally of finite
type acting on `X` locally of finite type, with `(g, x) ↦ (g x, x)` surjective. The connected
components of `X` are irreducible and quasi-compact. (`X ⊗_A k ⟶ X` is a homeomorphism; the case of
a field.) -/
theorem isIrreducible_isCompact_connectedComponent_of_action_of_isArtinianRing
    [Surjective (ModObj.leftSMul G X).left] (x : X.left) :
    IsIrreducible (connectedComponent x) ∧ IsCompact (connectedComponent x) := by
  let q := Spec.map (CommRingCat.ofHom (residue A))
  let _ := modObjPullback q G X
  have : LocallyOfFiniteType ((Over.pullback q).obj G).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd G.hom q))
  have : LocallyOfFiniteType ((Over.pullback q).obj X).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd X.hom q))
  have : Surjective (ModObj.leftSMul ((Over.pullback q).obj G) ((Over.pullback q).obj X)).left :=
    surjective_leftSMul_pullback q G X
  let eX : ((Over.pullback q).obj X).left ≃ₜ X.left :=
    (isHomeomorph_pullback_fst_residue X.hom).homeomorph
  obtain ⟨y, rfl⟩ := eX.surjective x
  rw [← homeomorph_image_connectedComponent eX y]
  exact ⟨(isIrreducible_connectedComponent_of_action ((Over.pullback q).obj G) y).image _
      eX.continuous.continuousOn,
    (isCompact_connectedComponent_of_action ((Over.pullback q).obj G) y).image eX.continuous⟩

end SGA.SGA3.ExposeVIA
