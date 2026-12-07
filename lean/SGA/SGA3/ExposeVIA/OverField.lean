/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.Basic
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.IdentitySubgroup
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.QuasiCompact
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.Separated
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.SmoothCharacteristicZero
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.SmoothPerfectField
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverFieldProperties.Reduction
import StacksFrontier.AlgebraicGeometry.Groupoids.GroupSchemeProperties.Immersion

/-!
# SGA 3, Exposé VI_A: group schemes over a field

SGA states §§0–5 over an artinian local ring `A`. Here the base is a field; every statement says
so. No finiteness is assumed unless stated. The results are in the Stacks Project (chapter
"Groupoid schemes", 047J–047U, 0B7N–0B7V).

* 0.2, 0.3, 0.5.1, 0.5.2.
* 1.3.1 (2), (i) ⇒ (ii), over a perfect field.
* 2.4, 2.6.2, 2.6.5: the neutral component `G⁰`. Stacks constructs it on the connected component of
  the neutral element; we prove that this is the irreducible component (2.6.5 (i) (a)), and that
  `G⁰ = G` for connected `G` (2.6.5 (iii)).
* 6.9 for groups locally of finite type.

Missing: the artinian base, 2.6.5 (ii) "characteristic", 6.9 in general (it is in Stacks, 047O), and
everything about quotients (3.2 and its consequences).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.GroupScheme

namespace SGA.SGA3.ExposeVIA

variable {k : Type u} [Field k] (G : Grp (Over (Spec (.of k))))

/-- VI_A 0.2, over a perfect field: the reduced subscheme of a group scheme is a closed subgroup
scheme. -/
theorem exists_reduced_subgroup [PerfectField k] :
    let I := Scheme.IdealSheafData.vanishingIdeal (⊤ : TopologicalSpace.Closeds G.X.left)
    ∃ H : ClosedSubgroupScheme G, ∃ e : Over.mk (I.subschemeι ≫ G.X.hom) ≅ H.carrier.X,
      Over.homMk I.subschemeι = e.hom ≫ H.ι.hom.hom :=
  exists_closedSubgroupScheme_reduction G

/-- VI_A 0.3, over a field: a group scheme is separated. -/
theorem isSeparated : G.X.left.IsSeparated := isSeparated_of_groupScheme_over_field G

/-- VI_A 0.5.1, over a field: an irreducible group scheme is quasi-compact. -/
theorem compactSpace_of_irreducibleSpace (G : Over (Spec (.of k))) [GrpObj G]
    [IrreducibleSpace G.left] : CompactSpace G.left := compactSpace_of_irreducibleSpace_grpObj k G

/-- VI_A 0.5.2, over a field: a subgroup scheme (a homomorphism which is an immersion) is closed. -/
theorem isClosedImmersion_of_isImmersion {H G : Grp (Over (Spec (.of k)))} (i : H ⟶ G)
    [IsImmersion i.hom.hom.left] : IsClosedImmersion i.hom.hom.left :=
  AlgebraicGeometry.isClosedImmersion_of_isImmersion i

/-- VI_A 1.3.1 (2), (i) ⇒ (ii), over a perfect field: a reduced group scheme locally of finite type
is smooth. -/
theorem smooth_of_isReduced [PerfectField k] (G : Over (Spec (.of k))) [GrpObj G]
    [LocallyOfFiniteType G.hom] [IsReduced G.left] : Smooth G.hom :=
  letI := grpObjOverMk G
  smooth_of_isReduced_groupScheme_of_perfectField k G.left G.hom

/-- VI_A 2.6.5 (i), over a field: the neutral component `G⁰`, a closed subgroup scheme of `G`. -/
noncomputable def neutralComponent : ClosedSubgroupScheme G := identityComponent k G

/-- VI_A 2.6.5 (ii): `G⁰` is geometrically irreducible. -/
theorem geometricallyIrreducible_neutralComponent :
    GeometricallyIrreducible (neutralComponent G).carrier.X.hom :=
  identityComponent_geometricallyIrreducible k G

/-- VI_A 2.6.5 (ii): `G⁰` is quasi-compact. -/
theorem compactSpace_neutralComponent : CompactSpace (neutralComponent G).carrier.X.left :=
  identityComponent_compactSpace k G

/-- VI_A 2.6.5 (i) (b): `G⁰ ⟶ G` is a flat closed immersion. -/
theorem flat_neutralComponent : Flat (neutralComponent G).ι.hom.hom.left :=
  identityComponent_flat k G

/-- VI_A 2.6.5 (i): the underlying set of `G⁰` is the connected component of the neutral
element. -/
theorem range_neutralComponent :
    Set.range (neutralComponent G).ι.hom.hom.left = connectedComponent (identityPoint k G) :=
  identityComponent_range k G

/-- VI_A 2.4, over a field: `G⁰` is irreducible. -/
theorem irreducibleSpace_neutralComponent :
    IrreducibleSpace (neutralComponent G).carrier.X.left := by
  have := geometricallyIrreducible_neutralComponent G
  have : Subsingleton (Spec (.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  have : Nonempty (Spec (.of k)) := inferInstanceAs (Nonempty (PrimeSpectrum k))
  exact GeometricallyIrreducible.irreducibleSpace_of_subsingleton
    (neutralComponent G).carrier.X.hom

/-- VI_A 2.6.5 (i) (a): the underlying set of `G⁰` is the irreducible component of the neutral
element. -/
theorem range_neutralComponent_eq_irreducibleComponent :
    Set.range (neutralComponent G).ι.hom.hom.left = irreducibleComponent (identityPoint k G) := by
  have := irreducibleSpace_neutralComponent G
  have hirr : IsIrreducible (Set.range (neutralComponent G).ι.hom.hom.left) := by
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image _
      (neutralComponent G).ι.hom.hom.left.continuous.continuousOn
  refine eq_irreducibleComponent hirr.2 ?_
  rw [range_neutralComponent]
  exact isIrreducible_irreducibleComponent.isConnected.isPreconnected.subset_connectedComponent
    mem_irreducibleComponent

/-- VI_A 2.6.5 (i), uniqueness: a flat closed subgroup scheme whose underlying set is the
irreducible component of the neutral element is uniquely isomorphic to `G⁰` over `G`. -/
theorem existsUnique_iso_neutralComponent (H : ClosedSubgroupScheme G) [Flat H.ι.hom.hom.left]
    (hH : Set.range H.ι.hom.hom.left = irreducibleComponent (identityPoint k G)) :
    ∃! e : H.carrier ≅ (neutralComponent G).carrier, e.hom ≫ (neutralComponent G).ι = H.ι :=
  identityComponent_unique k G H (hH.trans
    ((range_neutralComponent_eq_irreducibleComponent G).symm.trans (range_neutralComponent G)))

/-- VI_A 2.6.5 (iii): if `G` is connected, then `G⁰ = G`. -/
theorem isIso_neutralComponent [ConnectedSpace G.X.left] :
    IsIso (neutralComponent G).ι.hom.hom.left := by
  have := (neutralComponent G).isClosedImmersion
  have := flat_neutralComponent G
  have : Surjective (neutralComponent G).ι.hom.hom.left := ⟨by
    rw [← Set.range_eq_univ, range_neutralComponent]
    exact PreconnectedSpace.connectedComponent_eq_univ _⟩
  exact isIso_of_mono_of_strongEpi _

/-- VI_A 2.6.2, over a field: a connected group scheme is irreducible. -/
theorem irreducibleSpace_of_connectedSpace (G : Over (Spec (.of k))) [GrpObj G]
    [ConnectedSpace G.left] : IrreducibleSpace G.left :=
  AlgebraicGeometry.irreducibleSpace_of_connectedSpace G

/-- VI_A 6.9, for `G` locally of finite type: in characteristic zero, a group scheme is smooth. -/
theorem smooth_of_charZero [CharZero k] (G : Over (Spec (.of k))) [GrpObj G]
    [LocallyOfFiniteType G.hom] : Smooth G.hom :=
  letI := grpObjOverMk G
  smooth_of_groupScheme_of_charZero k G.left G.hom

/-- VI_A 6.9, for `G` locally of finite type: in characteristic zero, a group scheme is reduced.
(The case without finiteness is Stacks 047O.) -/
theorem isReduced_of_charZero [CharZero k] (G : Over (Spec (.of k))) [GrpObj G]
    [LocallyOfFiniteType G.hom] : IsReduced G.left :=
  letI := grpObjOverMk G
  isReduced_of_groupScheme_of_charZero k G.left G.hom

end SGA.SGA3.ExposeVIA
