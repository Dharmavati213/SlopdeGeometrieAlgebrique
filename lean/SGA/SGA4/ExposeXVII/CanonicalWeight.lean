/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Axiom Math, SlopdeGeometrieAlgebrique contributors
-/
-- Parts of this file are adapted from the Stacks Project in Lean by Axiom Math (Apache-2.0):
-- https://github.com/AxiomMath/Stacks/blob/012108f61d7f92a6ffc35ec3f263b6da5d438125/StacksFrontier/AlgebraicGeometry/MoreMorphisms/Weighting/LimitDescent/ConstructibleFibreSum.lean
-- They were changed for this repository.
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.Weighting.FlatLength
import StacksFrontier.RingTheory.Length.FlatLocalHom

/-!
# SGA 4, Exposé XVII, 6.2.4: the canonical weights multiply

A flat, locally quasi-finite morphism `f : X → Y`, locally of finite presentation, has a canonical
weight at each point `x`: the length of `𝒪_x / 𝔪_{f(x)} 𝒪_x` times the inseparable degree of
`κ(x)` over `κ(f(x))`. For a composite, the weights multiply (`flatQuasiFiniteWeight_comp`). This is
what condition (Var 3) of XVII.6.2.3 needs.
-/

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace SGA.SGA4.ExposeXVII

/-- The residue field extensions of a locally quasi-finite morphism are finite. -/
theorem finite_residueField_of_locallyQuasiFinite {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyQuasiFinite f] (x : X) :
    letI := (f.residueFieldMap x).hom.toAlgebra
    Module.Finite (Y.residueField (f x)) (X.residueField x) := by
  have hres : RingHom.QuasiFinite (X.residue x).hom :=
    .of_finite (.of_surjective _ (X.residue_surjective x))
  have hcomp := hres.comp (f.quasiFiniteAt x)
  have heq := congrArg CommRingCat.Hom.hom (Scheme.residue_residueFieldMap f x)
  change (f.residueFieldMap x).hom.comp (Y.residue (f x)).hom =
    (X.residue x).hom.comp (f.stalkMap x).hom at heq
  rw [← heq] at hcomp
  have hqf : (f.residueFieldMap x).hom.QuasiFinite := .of_comp hcomp
  let := (f.residueFieldMap x).hom.toAlgebra
  have : Algebra.QuasiFinite (Y.residueField (f x)) (X.residueField x) :=
    RingHom.quasiFinite_algebraMap.mp hqf
  exact Module.Finite.of_quasiFinite

/-- The inseparable degrees of the residue fields multiply. -/
theorem finInsepDegree_residueField_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [LocallyQuasiFinite g] (x : X) :
    letI := (g.residueFieldMap (f x)).hom.toAlgebra
    letI := (f.residueFieldMap x).hom.toAlgebra
    letI := ((f ≫ g).residueFieldMap x).hom.toAlgebra
    Field.finInsepDegree (Z.residueField (g (f x))) (Y.residueField (f x)) *
        Field.finInsepDegree (Y.residueField (f x)) (X.residueField x) =
      Field.finInsepDegree (Z.residueField ((f ≫ g) x)) (X.residueField x) := by
  let F := Z.residueField (g (f x))
  let E := Y.residueField (f x)
  let K := X.residueField x
  let _ : Algebra F E := (g.residueFieldMap (f x)).hom.toAlgebra
  let _ : Algebra E K := (f.residueFieldMap x).hom.toAlgebra
  let _ : Algebra F K := ((f ≫ g).residueFieldMap x).hom.toAlgebra
  have hcomp : ((f ≫ g).residueFieldMap x).hom =
      (f.residueFieldMap x).hom.comp (g.residueFieldMap (f x)).hom :=
    congrArg CommRingCat.Hom.hom (Scheme.residueFieldMap_comp f g x)
  have : IsScalarTower F E K := IsScalarTower.of_algebraMap_eq' hcomp
  have : Module.Finite F E := finite_residueField_of_locallyQuasiFinite g (f x)
  exact Field.finInsepDegree_mul_finInsepDegree_of_isAlgebraic F E K

/-- The canonical weights multiply: `w_{g ∘ f}(x) = w_f(x) w_g(f(x))`. -/
theorem flatQuasiFiniteWeight_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) [Flat f] [Flat g]
    [LocallyQuasiFinite g] (x : X) :
    flatQuasiFiniteWeight (f ≫ g) x = flatQuasiFiniteWeight f x * flatQuasiFiniteWeight g (f x) := by
  have hs : ((f ≫ g).stalkMap x).hom = (f.stalkMap x).hom.comp (g.stalkMap (f x)).hom :=
    congrArg CommRingCat.Hom.hom (Scheme.Hom.stalkMap_comp f g x)
  have hl := length_quotient_maximalIdeal_map_mul_eq (f := (g.stalkMap (f x)).hom)
    (g := (f.stalkMap x).hom) inferInstance inferInstance (Flat.stalkMap g (f x))
    (Flat.stalkMap f x)
  rw [← hs] at hl
  have hl' := congrArg ENat.toNat hl
  rw [ENat.toNat_mul] at hl'
  have hi := finInsepDegree_residueField_comp f g x
  simp only [flatQuasiFiniteWeight]
  have h1 := congrArg (Nat.cast : ℕ → ℤ) hl'
  have h2 := congrArg (Nat.cast : ℕ → ℤ) hi
  push_cast at h1 h2
  have helper : ∀ {a b c d e k : ℤ}, a * b = e → c * d = k → e * k = b * d * (a * c) := by
    rintro a b c d _ _ rfl rfl
    ring
  exact helper h1 h2

end SGA.SGA4.ExposeXVII
