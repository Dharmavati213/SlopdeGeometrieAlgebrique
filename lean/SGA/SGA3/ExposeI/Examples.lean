/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.DiagonalizableExamples
import StacksFrontier.AlgebraicGeometry.GroupScheme.Examples.Additive
import StacksFrontier.AlgebraicGeometry.GroupScheme.Examples.Constant

/-!
# SGA 3, Exposé I, §4.1–4.4: first examples of group schemes

* 4.1: constant groups (Stacks 03YW).
* 4.2: affine group schemes and Hopf algebras (mathlib), over an affine base only.
* 4.3.1, 4.3.2: the additive and the multiplicative group (Stacks 022V, 022U).
* 4.4: diagonalizable groups (`SGA.Foundations.GroupScheme.Diagonalizable`).

4.3.3 (the ring scheme `𝕆`) and 4.5 (classical groups, in part) are in `ClassicalGroups`. Missing:
4.2 over a base that is not affine.
-/

universe v u

open CategoryTheory Opposite Limits MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry

namespace SGA.SGA3.ExposeI

/-- I.4.1: the `T`-points of the constant group scheme `G_S` are the locally constant maps
`T → G`, as a group. -/
alias constantGroupPoints := AlgebraicGeometry.constantGroupSchemePointsIsoLocallyConstantMaps

/-- I.4.2, for an affine base `Spec R`: the functor from commutative Hopf `R`-algebras to group
schemes over `Spec R` is fully faithful. -/
noncomputable alias hopfAlgebraFullyFaithful := AlgebraicGeometry.hopfSpec.fullyFaithful

/-- I.4.2, for an affine base `Spec R`: a group scheme comes from a Hopf `R`-algebra iff it is
affine. -/
theorem essImage_hopfAlgebra {R : CommRingCat.{u}} {G : Grp (Over (Spec R))} :
    (hopfSpec R).essImage G ↔ IsAffine G.X.left := essImage_hopfSpec

/-- I.4.3.1: the additive group `𝔾_{a,S}` represents `T ↦ Γ(T, 𝒪_T)`. -/
noncomputable alias additiveGroupRepresentableBy :=
  AlgebraicGeometry.additiveGroupBaseChangeRepresentableBy

/-- I.4.3.2: the `T`-points of the multiplicative group `𝔾_{m,S}` are `Γ(T, 𝒪_T)ˣ`, as a group. -/
noncomputable alias multiplicativeGroupPoints := AlgebraicGeometry.baseChangePointsIsoGlobalUnits

/-- I.4.4.1, I.4.4.2: the group scheme `D_S(M)`. SGA's commutative group `M` is written
multiplicatively and lives in the universe of `S`. -/
noncomputable alias diagonalizable := AlgebraicGeometry.diagonalizableGroup

/-- I.4.4.1: `D_S(M)(T) = Hom(M, Γ(T, 𝒪_T)ˣ)`, as a group. -/
noncomputable alias diagonalizablePoints := AlgebraicGeometry.diagonalizableGroupPoints

/-- I.4.4.2: `D_S(M)` is affine over `S`. -/
theorem isAffineHom_diagonalizable (S : Scheme.{u}) (M : Type u) [CommGroup M] :
    IsAffineHom (diagonalizableGroup S M).hom := inferInstance

/-- I.4.4.2, for an affine base `Spec R`: `D(M)` is the group scheme of the Hopf algebra `R[M]`,
whose diagonal map sends `x ∈ M` to `x ⊗ x`. -/
noncomputable alias diagonalizableSpecIso := AlgebraicGeometry.diagonalizableGroupSpecIso

/-- I.4.4.3: the functor `M ↦ D_S(M)`. -/
noncomputable alias diagonalizableFunctor := AlgebraicGeometry.diagonalizableGroupFunctor

/-- I.4.4.3: `D_S` commutes with extension of the base (on objects). -/
noncomputable alias baseChangeDiagonalizableIso :=
  AlgebraicGeometry.baseChangeDiagonalizableGroupIso

/-- I.4.4.3: a group scheme over `S` is diagonalizable if it is isomorphic to some `D_S(M)`. -/
def IsDiagonalizable {S : Scheme.{u}} (G : Grp (Over S)) : Prop :=
  ∃ (M : Type u) (_ : CommGroup M), Nonempty (G ≅ Grp.mk (diagonalizableGroup S M))

/-- I.4.4.3: the base change of a diagonalizable group is diagonalizable. -/
theorem IsDiagonalizable.baseChange {S S' : Scheme.{u}} {G : Grp (Over S)}
    (h : IsDiagonalizable G) (f : S' ⟶ S) :
    IsDiagonalizable ((GroupScheme.baseChange f).obj G) := by
  obtain ⟨M, _, ⟨e⟩⟩ := h
  exact ⟨M, inferInstance,
    ⟨(GroupScheme.baseChange f).mapIso e ≪≫ baseChangeDiagonalizableGroupIso f⟩⟩

/-- I.4.4.4: `D_S(ℤ) = 𝔾_{m,S}`. -/
noncomputable alias diagonalizableIntIso := AlgebraicGeometry.diagonalizableGroupIntIso

/-- I.4.4.4: `D_S(ℤ/n)(T)` is the group of `n`-th roots of unity of `Γ(T, 𝒪_T)`. -/
noncomputable alias diagonalizableZModPoints := AlgebraicGeometry.diagonalizableGroupZModPoints

/-- I.4.4.4: `D_S(M)` is flat over `S`. -/
theorem flat_diagonalizable (S : Scheme.{u}) (M : Type u) [CommGroup M] :
    Flat (diagonalizableGroup S M).hom := inferInstance

end SGA.SGA3.ExposeI
