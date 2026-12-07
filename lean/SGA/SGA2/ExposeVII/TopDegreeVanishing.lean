/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeVII.RegularVanishing
import SGA.SGA2.ExposeVI.AffineLocalCohomologySheaf
import SGA.SGA2.ExposeIII.HigherVanishingOnStructure
import SGA.SGA2.ExposeV.RegularLocalFiniteFreeVanishing

/-!
# SGA 2, III.3.12: vanishing of `ℋⁱ_Y` in high degrees is tested on `𝒪_X`

Let `X` be locally noetherian, `Y` closed and `m` an integer. If `ℋⁱ_Y(𝒪_X) = 0` for all `i > m`,
then `ℋⁱ_Y(F) = 0` for all `i > m` and all coherent `F`.

On an affine chart `ℋⁱ_Y` vanishes in degrees above the number of equations of `Y`, so one can
descend on `i`: a finite module `M` is a quotient of a finite free module `L`, and
`ℋⁱ_Y(L) → ℋⁱ_Y(M) → ℋⁱ⁺¹_Y(K)` is exact.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry
open SGA.SGA2.ExposeVI

namespace SGA.SGA2.ExposeVII

set_option backward.isDefEq.respectTransparency false

section Affine

variable {R : CommRingCat.{u}} [IsNoetherianRing R] (I : Ideal R)

/-- `Hⁿ_I(N)` vanishes for every module `N` when `n` is larger than some integer. -/
theorem exists_forall_isZero_torsionCohomology :
    ∃ d : ℕ, ∀ n, d < n → ∀ N : ModuleCat.{u} R, IsZero ((torsionCohomology I n).obj N) := by
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian I
  refine ⟨s.toList.length, fun n hn N => ?_⟩
  have hI : ExposeII.koszulIdeal s.toList = I := by
    rw [ExposeII.koszulIdeal, ← hs]
    congr 1
    ext x
    simp
  rw [ModuleCat.isZero_iff_subsingleton]
  have h := ExposeIII.III_3_12_koszul s.toList N hn
  rw [hI] at h
  exact ((torsionCohomologyIsoH_Z I n N).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr).mpr h

attribute [local instance] HasDerivedCategory.standard

/-- If `Hⁱ_I(R) = 0` for all `i > m` then `Hⁱ_I(M) = 0` for all `i > m` and all finite `M`. -/
theorem isZero_torsionCohomology_of_unit (m : ℕ)
    (h : ∀ i, m < i → IsZero ((torsionCohomology I i).obj (ModuleCat.of R R))) (i : ℕ)
    (hi : m < i) (M : ModuleCat.{u} R) [Module.Finite R M] :
    IsZero ((torsionCohomology I i).obj M) := by
  obtain ⟨d, hd⟩ := exists_forall_isZero_torsionCohomology I
  -- descending induction on `i`, starting above `d`
  suffices H : ∀ k i : ℕ, m < i → d < i + k → ∀ (M : ModuleCat.{u} R) [Module.Finite R M],
      IsZero ((torsionCohomology I i).obj M) from H (d + 1) i hi (by omega) M
  intro k
  induction k with
  | zero => exact fun i _ hdi M _ => hd i (by simpa using hdi) M
  | succ k ih =>
    intro i hi hk M _
    obtain ⟨r, S, hS, h2, h3, h1⟩ := exists_finiteFree_shortExact M
    subst h3
    let E := Stacks.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives
      (ExposeII.powerTorsionFunctor I)
    have hadd : (torsionCohomology I i).Additive := E.additive i
    have hz₂ : IsZero ((torsionCohomology I i).obj S.X₂) := by
      rw [h2]
      exact ExposeV.isZero_obj_finiteFree (torsionCohomology I i) (h i hi) r
    have hz₁ : IsZero ((torsionCohomology I (i + 1)).obj S.X₁) := ih (i + 1) (by omega) (by omega) _
    exact (E.exact_δ₁ hS i).isZero_of_both_zeros (hz₂.eq_of_src _ _) (hz₁.eq_of_tgt _ _)

end Affine

variable {X : Scheme.{u}} [IsLocallyNoetherian X]

/-- **SGA 2 III.3.12**: let `X` be a locally noetherian scheme, `Y` a closed subset and `m` an
integer. If `ℋⁱ_Y(𝒪_X) = 0` for all `i > m`, then `ℋⁱ_Y(F) = 0` for all `i > m` and every coherent
module `F` (the converse is trivial). -/
theorem isZero_schemeLocalCohomology_of_unit (Y : Closeds X) (m : ℕ)
    (h : ∀ i, m < i → IsZero ((schemeLocalCohomology Y i).obj
      (SheafOfModules.unit X.ringCatSheaf : X.Modules)))
    (F : X.Modules) [F.IsFinitePresentation] (i : ℕ) (hi : m < i) :
    IsZero ((schemeLocalCohomology Y i).obj F) := by
  refine schemeModule_isZero_of_stalk_subsingleton _ fun x => ?_
  refine not_nontrivial_iff_subsingleton.mp fun hx => ?_
  obtain ⟨U, hU, hxU, _, hfin⟩ :=
    ExposeIII.exists_affine_mem_subset_finiteCoefficients F (V := ⊤) (x := x) (by simp)
  have hN : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let R := Γ(X, U)
  obtain ⟨I, hI⟩ := exists_affineSupportClosed_eq R (schemeClosedSupportPreimage hU.fromSpec Y)
  let M := (moduleSpecΓFunctor (R := R)).obj (F.restrict hU.fromSpec)
  have hM : Module.Finite R M := hfin
  let eF : tilde M ≅ F.restrict hU.fromSpec := asIso (F.restrict hU.fromSpec).fromTildeΓ
  -- `ℋʲ_Y` on the chart is the sheaf of the module `Hʲ_I`
  have hchart : ∀ (G : X.Modules) (N : ModuleCat.{u} R), (tilde N ≅ G.restrict hU.fromSpec) →
      ∀ j, Nonempty (((schemeLocalCohomology Y j).obj G).restrict hU.fromSpec ≅
        tilde ((torsionCohomology I j).obj N)) := fun G N e j =>
    ⟨(schemeLocalCohomologyRestrictIso hU.fromSpec Y j).app G ≪≫
      (schemeLocalCohomology (schemeClosedSupportPreimage hU.fromSpec Y) j).mapIso e.symm ≪≫
      eqToIso (by rw [← hI]) ≪≫ schemeLocalCohomologyTildeIso I j N⟩
  have hunit : ∀ j, m < j → IsZero ((torsionCohomology I j).obj (ModuleCat.of R R)) := by
    intro j hj
    obtain ⟨e⟩ := hchart (SheafOfModules.unit X.ringCatSheaf) (ModuleCat.of R R)
      (Scheme.Modules.restrictUnitIso hU.fromSpec).symm j
    have hz : IsZero (tilde ((torsionCohomology I j).obj (ModuleCat.of R R))) :=
      ((Scheme.Modules.restrictFunctor hU.fromSpec).map_isZero (h j hj)).of_iso e.symm
    have hs : Module.support R ((torsionCohomology I j).obj (ModuleCat.of R R)) = ∅ := by
      rw [← schemeModuleSupport_tilde]
      refine Set.eq_empty_of_forall_notMem fun p hp => ?_
      have h0 := (TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero _).mp
        ((SheafOfModules.toSheaf (Spec R).ringCatSheaf).map_isZero hz) p
      exact not_nontrivial_iff_subsingleton.mpr (AddCommGrpCat.isZero_iff_subsingleton.mp h0) hp
    rw [ModuleCat.isZero_iff_subsingleton]
    exact Module.support_eq_empty_iff.mp hs
  obtain ⟨e⟩ := hchart F M eF i
  have hzero : IsZero ((torsionCohomology I i).obj M) :=
    isZero_torsionCohomology_of_unit I m hunit i hi M
  have hsupp : schemeModuleSupport (((schemeLocalCohomology Y i).obj F).restrict hU.fromSpec) =
      ∅ := by
    rw [schemeModuleSupport_eq_of_iso e, schemeModuleSupport_tilde, Module.support_eq_empty_iff]
    exact ModuleCat.isZero_iff_subsingleton.mp hzero
  rw [schemeModuleSupport_restrict] at hsupp
  obtain ⟨p, rfl⟩ : x ∈ Set.range hU.fromSpec := hU.range_fromSpec.symm ▸ hxU
  exact (Set.eq_empty_iff_forall_notMem.mp hsupp p) hx

end SGA.SGA2.ExposeVII
