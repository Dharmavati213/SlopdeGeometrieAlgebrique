/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXII.ReductiveCentreField

/-!
# SGA 3, Exposé XII: groups with connected fibres

A connected group over a field has a rational point, the unit. So it stays connected over every larger field.

* `hasConnectedGeometricFibres_of_connectedSpace`: if the fibres of a group are connected, the geometric fibres are connected.
* `image_le_maximalTorus_of_connectedSpace`: 4.5 with SGA's hypothesis on the fibres.
* `IsReductiveCentre.le_maximalTorus_of_connectedSpace`: 4.6 with SGA's hypothesis on the fibres.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory IsLocalRing
open MonObj SGA.SGA3.ExposeVIB SGA.SGA3.ExposeXI GroupScheme

namespace SGA.SGA3.ExposeXII

variable {S : Scheme.{u}} {G : Grp (Over S)}

/-- If the fibres of a group are connected, the geometric fibres are connected. -/
theorem hasConnectedGeometricFibres_of_connectedSpace (h : ∀ s : S, ConnectedSpace (fibre G.X s).left) : HasConnectedGeometricFibres G := fun Ω _ _ q ↦ by
  let s := q (closedPoint Ω)
  let p := S.fromSpecResidueField s
  obtain ⟨b, hb⟩ := exists_comp_fromSpecResidueField q (s := s) rfl
  have h1 : ConnectedSpace ↥(pullback G.X.hom p) := h s
  let e : 𝟙_ (Over (Spec (.of (S.residueField s)))) ⟶ (fibre G.X s) := η
  have h2 : GeometricallyConnected (pullback.snd G.X.hom p) :=
    geometricallyConnected_of_connectedSpace_of_section _ e.left (Over.w e)
  have h3 : ConnectedSpace ↥(pullback (pullback.snd G.X.hom p) b) := inferInstance
  have h4 : ConnectedSpace ↥(pullback G.X.hom (b ≫ p)) :=
    (pullbackLeftPullbackSndIso G.X.hom p b).hom.homeomorph.surjective.connectedSpace (Scheme.Hom.continuous _)
  rwa [hb] at h4

variable {T : Over S} [IsAffineHom G.X.hom] [Smooth G.X.hom]

/-- XII 4.5: let `G` be a smooth affine group over `S` with connected fibres, and `K` a maximal torus of `G_T`. The values of a central homomorphism
`u : H ⟶ G_T` are in `K`, if `H` is of multiplicative type and of finite type. -/
theorem image_le_maximalTorus_of_connectedSpace (hG : ∀ s : S, ConnectedSpace (fibre G.X s).left) {K : SubgroupSections G T} (hK : IsMaximalTorus K)
    {H : Grp (Over T.left)} (hH : ExposeIX.IsMultiplicativeType H) [LocallyOfFiniteType H.X.hom] (u : H ⟶ (GroupScheme.baseChange T.hom).obj G)
    (hu : IsCentralSubgroup (SubgroupSections.image u)) : SubgroupSections.image u ≤ K :=
  image_le_maximalTorus (hasConnectedGeometricFibres_of_connectedSpace hG) hK hH u hu

/-- XII 4.6: let `G` be a smooth affine group over `S` with connected fibres. The reductive centre is contained in every maximal torus. -/
theorem IsReductiveCentre.le_maximalTorus_of_connectedSpace (hG : ∀ s : S, ConnectedSpace (fibre G.X s).left) {Z K : SubgroupSections G T}
    (hZ : IsReductiveCentre Z) (hK : IsMaximalTorus K) : Z ≤ K := hZ.le_maximalTorus (hasConnectedGeometricFibres_of_connectedSpace hG) hK

end SGA.SGA3.ExposeXII
