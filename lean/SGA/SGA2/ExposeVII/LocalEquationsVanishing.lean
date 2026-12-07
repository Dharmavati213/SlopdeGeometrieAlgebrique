/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeIII.ComponentChains
import SGA.SGA2.ExposeVI.SupportedExtLimitVanishing
import SGA.SGA2.ExposeVII.TopDegreeVanishing

/-!
# SGA 2, III.3: two remarks

* `componentsMeet_of_depth_eq_dim`: the remark after III.3.7. A connected Cohen–Macaulay scheme is connected in
  codimension one;
* `isZero_schemeLocalCohomology_of_local_equations`: the remark after III.3.12. If the closed set `Y` is given locally by
  `m` equations, then `ℋⁱ_Y(F) = 0` for `i > m` and for every quasi-coherent module `F`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry Relation
open SGA.SGA2.ExposeVI

namespace SGA.SGA2.ExposeVII

set_option backward.isDefEq.respectTransparency false

/-- The remark after III.3.7: let `X` be locally noetherian, connected and Cohen–Macaulay (the depth of each local ring is
its dimension). Then `d = 2` can be taken in III.3.7: two irreducible components are joined by a chain of components, in
which two neighbours meet at a point where the local ring of `X` has dimension at most `1`. -/
theorem componentsMeet_of_depth_eq_dim {X : Scheme.{u}} [IsLocallyNoetherian X] [PreconnectedSpace X]
    (hCM : ∀ x : X, ((ExposeIII.structureStalkDepth X x : ℕ∞) : WithBot ℕ∞) = ExposeIII.structureStalkDim X x)
    {C D : Set X} (hC : C ∈ irreducibleComponents X) (hD : D ∈ irreducibleComponents X) :
    ReflTransGen (ExposeIII.ComponentsMeetInCodimensionLt X 2) C D := by
  refine ExposeIII.III_3_7 2 (fun x hx => ?_) hC hD
  rw [← hCM x] at hx
  exact WithBot.coe_le_coe.mp hx

/-- The remark after III.3.12: let `X` be locally noetherian and `Y` closed. Suppose that each point has an affine open
neighbourhood `U` in which `Y` is given by at most `m` equations. Then `ℋⁱ_Y(F) = 0` for `i > m` and for every
quasi-coherent `F`. -/
theorem isZero_schemeLocalCohomology_of_local_equations {X : Scheme.{u}} [IsLocallyNoetherian X] (Y : Closeds X) (m : ℕ)
    (hY : ∀ x : X, ∃ (U : X.Opens) (hU : IsAffineOpen U) (fs : List Γ(X, U)), x ∈ U ∧ fs.length ≤ m ∧
      ExposeII.affineSupportClosed (ExposeII.koszulIdeal fs) = schemeClosedSupportPreimage hU.fromSpec Y)
    (F : X.Modules) [F.IsQuasicoherent] (i : ℕ) (hi : m < i) :
    IsZero ((schemeLocalCohomology Y i).obj F) := by
  refine isZero_of_forall_exists_restrict _ fun x => ?_
  obtain ⟨U, hU, fs, hxU, hfs, hI⟩ := hY x
  have hR : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  refine ⟨Spec Γ(X, U), hU.fromSpec, inferInstance, ?_, ?_⟩
  · rw [hU.range_fromSpec]
    exact hxU
  let N : ModuleCat.{u} Γ(X, U) := (moduleSpecΓFunctor (R := Γ(X, U))).obj (F.restrict hU.fromSpec)
  let e : tilde N ≅ F.restrict hU.fromSpec := asIso (F.restrict hU.fromSpec).fromTildeΓ
  let I := ExposeII.koszulIdeal fs
  -- the local cohomology of the module is zero above the number of equations
  have hmod : IsZero ((torsionCohomology I i).obj N) := by
    rw [ModuleCat.isZero_iff_subsingleton]
    exact ((torsionCohomologyIsoH_Z I i N).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr).mpr
      (ExposeIII.III_3_12_koszul fs N (lt_of_le_of_lt hfs hi))
  have hsheaf : IsZero ((schemeLocalCohomology (ExposeII.affineSupportClosed I) i).obj (F.restrict hU.fromSpec)) :=
    (((tilde.functor Γ(X, U)).map_isZero hmod).of_iso (schemeLocalCohomologyTildeIso I i N)).of_iso
      ((schemeLocalCohomology (ExposeII.affineSupportClosed I) i).mapIso e.symm)
  rw [hI] at hsheaf
  exact hsheaf.of_iso ((schemeLocalCohomologyRestrictIso hU.fromSpec Y i).app F)

end SGA.SGA2.ExposeVII
