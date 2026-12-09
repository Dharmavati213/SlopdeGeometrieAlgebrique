/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeVIB.IdentityComponent
import SGA.Foundations.GroupScheme.LieFunctor
import SGA.Foundations.GroupScheme.SquareZeroScheme

/-!
# SGA 3, Exposé VI_B, 3.2 (i): `Lie(G⁰/S) = Lie(G/S)`

Let `G` be a group scheme over `S`. An element of `Lie(G/S, M)(T)` is a point `u` of `G` with values
in the thickening `I(T, M)` that restricts to `1` along the zero section `τ : T ⟶ I(T, M)`. The zero
section is surjective on points (`zero_left_surjective`): at a point of `I(T, M)`, the coordinates
from `M` square to zero, so they vanish in the residue field. So `u` takes its values in the
neutral locus, i.e. `u ∈ G⁰(I(T, M))` (`lieSubgroup_le_neutralSubgroup`), and the Lie functors of
`G⁰` and `G` agree (`lieSubgroup_inf_neutralSubgroup`).

SGA states 3.2 (i) for group functors whose fibres are representable; here `G` is a group scheme.
3.2 (ii) a) is `map_mem_neutralLocus` (`IdentityComponent`); 3.2 (ii) b), c) are not formalized.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite SquareZero MonObj

namespace SGA.SGA3.ExposeVIB

variable {S : Scheme.{u}}

/-- The zero section `τ : T ⟶ I(T, M)` of a square-zero thickening of schemes is surjective on
points. -/
theorem zero_left_surjective (T : Over S) (M : Type u) [AddCommGroup M]
    [Module ((structureRing S).obj (op T)) M] :
    Function.Surjective (zero (structureRing S) T M).left := by
  intro t
  let X := I (structureRing S) T M
  let T' : Over S := Over.mk (X.left.fromSpecResidueField t ≫ X.hom)
  let g : T' ⟶ X := Over.homMk (X.left.fromSpecResidueField t)
  have hg : g = g ≫ ρ (structureRing S) T M ≫ zero (structureRing S) T M := by
    refine SquareZero.hom_ext (O := structureRing S) ?_ (fun m ↦ ?_)
    · simp only [Category.assoc, zero_ρ, Category.comp_id]
    · rw [res_comp, res_comp, res_zero_coord, map_zero, map_zero]
      have h2 : res (structureRing S) g (coord T M m) * res (structureRing S) g (coord T M m) = 0 := by
        rw [← map_mul, coord_mul_coord, map_zero]
      have : IsReduced T'.left := inferInstanceAs (IsReduced (Spec (X.left.residueField t)))
      have : _root_.IsReduced ((structureRing S).obj (op T')) :=
        inferInstanceAs (_root_.IsReduced Γ(T'.left, ⊤))
      exact IsNilpotent.eq_zero ⟨2, by rw [pow_two]; exact h2⟩
  let p : Spec (X.left.residueField t) := IsLocalRing.closedPoint _
  refine ⟨(g ≫ ρ (structureRing S) T M).left p, ?_⟩
  have h3 : g.left p = t := Scheme.fromSpecResidueField_apply _ _
  rw [← h3, ← Scheme.Hom.comp_apply, ← Over.comp_left, Category.assoc, ← hg]

variable (G : Over S) [GrpObj G]

/-- A point of `G` with values in `I(T, M)` that restricts to `1` along the zero section takes its
values in the neutral locus. -/
theorem mem_neutralLocus_of_zero_comp_eq_one {T : Over S} {M : Type u} [AddCommGroup M]
    [Module ((structureRing S).obj (op T)) M] (v : I (structureRing S) T M ⟶ G)
    (hv : zero (structureRing S) T M ≫ v = 1) (t : (I (structureRing S) T M).left) :
    v.left t ∈ GroupScheme.neutralLocus G := by
  obtain ⟨t', rfl⟩ := zero_left_surjective T M t
  rw [← Scheme.Hom.comp_apply, ← Over.comp_left, hv]
  exact one_mem_neutralLocus t'

/-- **VI_B 3.2 (i)**: every element of `Lie(G/S, M)(T)` lies in `G⁰(I(T, M))`. -/
theorem lieSubgroup_le_neutralSubgroup (T : Over S) (M : Type u) [AddCommGroup M]
    [Module ((structureRing S).obj (op T)) M] :
    lieSubgroup (structureRing S) (yonedaGrpObj G) T M ≤
      (neutralSubgroup G).obj (op (I (structureRing S) T M)) :=
  fun u hu ↦ mem_neutralLocus_of_zero_comp_eq_one G u (MonoidHom.mem_ker.mp hu)

/-- **VI_B 3.2 (i)**, `Lie(G⁰/S, M)(T) = Lie(G/S, M)(T)`: the points of `G⁰` with values in
`I(T, M)` that restrict to `1` on `T` are all the points of `G` with this property. -/
theorem lieSubgroup_inf_neutralSubgroup (T : Over S) (M : Type u) [AddCommGroup M]
    [Module ((structureRing S).obj (op T)) M] :
    lieSubgroup (structureRing S) (yonedaGrpObj G) T M ⊓
        (neutralSubgroup G).obj (op (I (structureRing S) T M)) =
      lieSubgroup (structureRing S) (yonedaGrpObj G) T M :=
  inf_eq_left.mpr (lieSubgroup_le_neutralSubgroup G T M)

end SGA.SGA3.ExposeVIB
