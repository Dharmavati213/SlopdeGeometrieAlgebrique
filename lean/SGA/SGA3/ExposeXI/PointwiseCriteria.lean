/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXI.Preliminaries
import StacksFrontier.AlgebraicGeometry.Morphisms.Unramified.AtPointCriteria
import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.AtPointCriteria
import StacksFrontier.AlgebraicGeometry.Morphisms.Unramified.Differentials
import StacksFrontier.AlgebraicGeometry.Morphisms.DifferentialsAndValuative.EtaleFlatUnramified

/-!
# SGA 3, Exposé XI, 1.3 and 1.4: unramified and étale morphisms, also at a point

Recalled from EGA IV 17.4.1 and 17.6.1; here from the Stacks Project in Lean (02GF, 02GU).
`UnramifiedAt f x` and `EtaleAt f x` are defined on affine neighbourhoods of `x`, so they are SGA's
"in a neighbourhood of `x`".

* 1.3 (i), a) ⇔ c): for `f` locally of finite type, `f` is unramified iff `Ω¹_{X/S} = 0`
  (`unramified_iff_isZero_relativeDifferentials_of_lft`, Stacks 02G5).
* 1.3 (ii): for `f` locally of finite type, `f` is unramified at `x` iff the fibre `X_s` is
  unramified over `κ(s)` at `x` (`unramifiedAt_iff_fiber`), iff `𝔯(A) B = 𝔯(B)` and `k(B)` is a
  finite separable extension of `k(A)`, for `A = 𝒪_{S,s} → B = 𝒪_{X,x}`
  (`unramifiedAt_iff_map_maximalIdeal`).
* 1.4 (i) at a point: `f` is étale at `x` iff it is flat and G-unramified at `x`
  (`etaleAt_iff_isFlatAt_and_gUnramifiedAt`, Stacks 02GV).
* 1.4 (ii): for `f` locally of finite presentation, `f` is étale at `x` iff `B` is flat over `A`
  and the condition of 1.3 (ii) holds (`etaleAt_iff_flat_and_map_maximalIdeal`). SGA needs no
  noetherian hypothesis for this form.

Not formalized: the clauses with completions (`Â → B̂` surjective, resp. an isomorphism, when
`k(A) = k(B)` and `A` is noetherian).
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace SGA.SGA3.ExposeXI

variable {X S : Scheme.{u}} (f : X ⟶ S) (x : X)

/-- **XI 1.3 (i)**, a) ⇔ c): for `f` locally of finite type, `f` is unramified iff
`Ω¹_{X/S} = 0`. -/
theorem unramified_iff_isZero_relativeDifferentials_of_lft [LocallyOfFiniteType f] :
    Unramified f ↔ Limits.IsZero f.relativeDifferentials := by
  rw [unramified_iff_locallyOfFiniteType_and_isZero_relativeDifferentials]
  exact ⟨And.right, fun h ↦ ⟨inferInstance, h⟩⟩

/-- **XI 1.3 (ii)**: `f` is unramified at `x` iff its fibre is unramified at `x`. -/
theorem unramifiedAt_iff_fiber [LocallyOfFiniteType f] :
    UnramifiedAt f x ↔ UnramifiedAt (f.fiberToSpecResidueField (f x)) (f.asFiber x) :=
  (unramifiedAt_tfae f x).out 1 2

/-- **XI 1.3 (ii)**: `f` is unramified at `x` iff, for `A = 𝒪_{S,s} → B = 𝒪_{X,x}`, one has
`𝔯(A) B = 𝔯(B)` and `k(B)` is a finite separable extension of `k(A)`. -/
theorem unramifiedAt_iff_map_maximalIdeal [LocallyOfFiniteType f] :
    UnramifiedAt f x ↔
      Ideal.map (f.stalkMap x).hom (IsLocalRing.maximalIdeal (S.presheaf.stalk (f x))) =
          IsLocalRing.maximalIdeal (X.presheaf.stalk x) ∧
        (letI := (f.residueFieldMap x).hom.toAlgebra
         Module.Finite (S.residueField (f x)) (X.residueField x) ∧
           Algebra.IsSeparable (S.residueField (f x)) (X.residueField x)) :=
  (unramifiedAt_tfae f x).out 1 7

/-- **XI 1.4 (ii)**: `f` is étale at `x` iff, for `A = 𝒪_{S,s} → B = 𝒪_{X,x}`, `B` is flat over
`A`, `𝔯(A) B = 𝔯(B)`, and `k(B)` is a finite separable extension of `k(A)`. -/
theorem etaleAt_iff_flat_and_map_maximalIdeal [LocallyOfFinitePresentation f] :
    EtaleAt f x ↔ (f.stalkMap x).hom.Flat ∧
      (Ideal.map (f.stalkMap x).hom (IsLocalRing.maximalIdeal (S.presheaf.stalk (f x))) =
          IsLocalRing.maximalIdeal (X.presheaf.stalk x) ∧
        (letI := (f.residueFieldMap x).hom.toAlgebra
         Module.Finite (S.residueField (f x)) (X.residueField x) ∧
           Algebra.IsSeparable (S.residueField (f x)) (X.residueField x))) :=
  (etaleAt_tfae f x).out 1 7

/-- **XI 1.4 (i)**, at a point: `f` is étale at `x` iff it is flat at `x` and G-unramified at `x`
(unramified and locally of finite presentation near `x`). Stacks 02GV. -/
alias etaleAt_iff_isFlatAt_and_gUnramifiedAt :=
  AlgebraicGeometry.etaleAt_iff_isFlatAt_and_gUnramifiedAt

end SGA.SGA3.ExposeXI
