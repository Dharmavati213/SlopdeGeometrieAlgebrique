/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeXII.ConnectedComponents
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.EtaleFundamental.BaseChangeEquivalence
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleProperHenselianLimit

/-!
# SGA 4, Exposé XII, 5.9: the fundamental group of a proper scheme over a henselian local ring

Let `X` be proper and connected over a henselian local ring. Then the closed fibre is connected
(`connectedSpace_closedFibre`), and has the same fundamental group as `X` (`fundamentalGroupClosedFibreEquiv`). In the second
statement the first one appears as an instance argument.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing

namespace SGA.SGA4.ExposeXII

variable (A : Type u) [CommRing A] [HenselianLocalRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A))

/-- The closed fibre of `X`, as a scheme over `X`. -/
noncomputable abbrev closedFibreMap :
    pullback f (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (maximalIdeal A)))) ⟶ X :=
  pullback.fst f (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (maximalIdeal A))))

/-- XII.5.9, first part: if `X` is proper over a henselian local ring, and connected (so not empty), then its closed fibre is
connected and not empty. -/
theorem connectedSpace_closedFibre [IsProper f] [ConnectedSpace X] :
    ConnectedSpace ↥(pullback f (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (maximalIdeal A))))) := by
  have hb := bijective_connectedComponentsMap_closedFibre A (f := f) (i := closedFibreMap A f)
    (f₀ := pullback.snd f (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (maximalIdeal A))))) (IsPullback.of_hasPullback _ _)
  let X₀ := pullback f (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (maximalIdeal A))))
  have hX : Subsingleton (_root_.ConnectedComponents X) := inferInstance
  have hs : Subsingleton (_root_.ConnectedComponents X₀) := hb.1.subsingleton
  have hn : Nonempty X₀ := by
    obtain ⟨c, -⟩ := hb.2 ((Classical.arbitrary X : X) : _root_.ConnectedComponents X)
    exact (ConnectedComponents.surjective_coe c).nonempty
  have hp : PreconnectedSpace X₀ := by
    rw [preconnectedSpace_iff_connectedComponent]
    refine fun x ↦ Set.eq_univ_of_forall fun y ↦ ?_
    exact ConnectedComponents.coe_eq_coe'.1 (Subsingleton.elim _ _)
  exact { toNonempty := hn }

/-- XII.5.9: if `X` is proper over a henselian local ring, the fundamental groups of the closed fibre and of `X`, at a geometric
point of the closed fibre, are isomorphic topological groups by the natural map. -/
noncomputable def fundamentalGroupClosedFibreEquiv [IsProper f] [ConnectedSpace X]
    [ConnectedSpace ↥(pullback f (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (maximalIdeal A)))))]
    (x : GeometricPoint (pullback f (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (maximalIdeal A)))))) :
    EtaleFundamentalGroup _ x ≃ₜ* EtaleFundamentalGroup X (x.map (closedFibreMap A f)) :=
  have : (finiteEtaleBaseChange (closedFibreMap A f)).IsEquivalence :=
    isEquivalence_finiteEtaleBaseChange_of_isProper_of_henselianLocalRing A f
  etaleFundamentalGroupContinuousMulEquivOfIsEquivalence (closedFibreMap A f) x

end SGA.SGA4.ExposeXII
