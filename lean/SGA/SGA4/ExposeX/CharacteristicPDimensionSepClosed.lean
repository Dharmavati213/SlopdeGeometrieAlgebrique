/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeX.CharacteristicPDimension
import SGA.SGA4.ExposeX.HenselianUpperBound
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionSheavesCurves.ScalarExtension

/-!
# SGA 4, Exposé X, 5.2, second part, over a separably closed field

Let `X` be separated and of finite type over a separably closed field `k` of characteristic `p > 0`, of dimension at most `d`. Then
`cd_p X ≤ d` (`etaleCohomologicalDimensionAt_le_of_isSepClosed`).

The case of an algebraically closed field is `etaleCohomologicalDimensionAt_le_of_isAlgClosed`. To pass from it to a separably closed
field, let `k̄` be an algebraic closure of `k`. Since `k` is separably closed, `k̄` is purely inseparable over `k`, so the projection
`X_{k̄} ⟶ X` is a universal homeomorphism (Stacks 04DF). Such a map does not change `cd_p` (VIII.1.1, Stacks 03SI), nor the dimension.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology

namespace SGA.SGA4.ExposeX

variable (p : ℕ) [Fact p.Prime]

/-- X.5.2, second part: let `X` be separated and of finite type over a separably closed field `k` of characteristic `p > 0`, of
dimension at most `d`. Then `cd_p X ≤ d`. (SGA: `X` quasi-projective; its footnote says that "separated" is enough. Here `X` is
quasi-compact and locally of finite type, that is, of finite type.) -/
theorem etaleCohomologicalDimensionAt_le_of_isSepClosed (k : Type u) [Field k] [IsSepClosed k] [CharP k p] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] [IsSeparated f] [CompactSpace X] {d : ℕ}
    (hd : topologicalKrullDim X ≤ d) : Scheme.etaleCohomologicalDimensionAt p X ≤ d := by
  let K := AlgebraicClosure k
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have hu : UniversalHomeomorphism (scalarExtensionFst k K f) :=
    scalarExtensionFst_universalHomeomorphism_of_isPurelyInseparable k K f
  have hhomeo : IsHomeomorph (scalarExtensionFst k K f) :=
    hu.universally_isHomeomorph _ _ _ IsPullback.of_id_snd
  have : IsIntegralHom (scalarExtensionFst k K f) :=
    ((universalHomeomorphism_iff_integral_universallyInjective_surjective _).1 hu).1
  have : CompactSpace (scalarExtension k K f) := QuasiCompact.compactSpace_of_compactSpace (scalarExtensionFst k K f)
  have hd' : topologicalKrullDim (scalarExtension k K f) ≤ d := by
    rw [IsHomeomorph.topologicalKrullDim_eq _ hhomeo]
    exact hd
  rw [← etaleCohomologicalDimensionAt_eq_of_universalHomeomorphism (scalarExtensionFst k K f)]
  exact etaleCohomologicalDimensionAt_le_of_isAlgClosed p K
    (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) hd'

end SGA.SGA4.ExposeX
