/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIII.ExtensionSheaf
import SGA.Foundations.Gluing.OpensGlueData
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Gluing local lifts (III.6.3, gluing step)

In the proof of III.6.3, SGA chooses local smooth lifts `Xⁱ` of the members `Uᵢ` of an affine
cover of `Xₙ` and isomorphisms `f_{ji} : Xⁱ|U_{ij} ≅ Xʲ|U_{ij}`; "if one had the cocycle condition
(1), the `Xⁱ` would glue by the `f_{ji}`, and hence define a solution `Xₙ₊₁` of the problem".

This file is that sentence: `exists_smooth_lift_of_opensGlueData`. The `Xⁱ` with their overlaps
and transition isomorphisms are gluing data along open subschemes
(`AlgebraicGeometry.Scheme.OpensGlueData`); if the overlaps lie over `U_i ∩ U_j` and the
closed immersions `Uᵢ ⟶ Xⁱ` are compatible in the glued scheme, the glued scheme is smooth over
the base and reduces to `X₀`. The gluing data built from local flat lifts and transition
isomorphisms satisfying the cocycle condition are in `LiftCechGluing.lean`.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace SGA.SGA1.ExposeIII

-- as in `TwoChartLift.lean`: needed for the open-cover and `isoOfRangeEq` steps below
set_option backward.isDefEq.respectTransparency false in
/-- III.6.3, gluing step: let `j : T₀ ⟶ T` be a morphism, `f₀ : X₀ ⟶ T₀`, `(Uᵢ)` an open cover of
`X₀`, and `D` gluing data whose pieces `Xⁱ = D.obj i` are smooth `T`-schemes reducing to the `Uᵢ`
(cartesian squares `kᵢ`), with overlaps `Vᵢⱼ` lying exactly over `Uᵢ ∩ Uⱼ`, transition maps over
`T`, and the closed immersions `kᵢ` compatible in the glued scheme. Then the glued scheme is a
smooth `T`-scheme reducing to `X₀`. -/
theorem exists_smooth_lift_of_opensGlueData {T T₀ X₀ : Scheme.{u}} (j : T₀ ⟶ T)
    (f₀ : X₀ ⟶ T₀) (D : Scheme.OpensGlueData.{u}) (U : D.J → X₀.Opens) (hU : ⨆ i, U i = ⊤)
    (q : ∀ i, D.obj i ⟶ T) [∀ i, Smooth (q i)] (k : ∀ i, (U i).toScheme ⟶ D.obj i)
    (hk : ∀ i, IsPullback (k i) ((U i).ι ≫ f₀) (q i) j)
    (hV : ∀ i l, k i ⁻¹ᵁ D.V i l = (U i).ι ⁻¹ᵁ U l)
    (hq : ∀ i l, D.t i l ≫ (D.V l i).ι ≫ q l = (D.V i l).ι ≫ q i)
    (hkt : ∀ i l, X₀.homOfLE (inf_le_left : U i ⊓ U l ≤ U i) ≫ k i ≫ D.ι i =
      X₀.homOfLE inf_le_right ≫ k l ≫ D.ι l) :
    ∃ (X : Scheme.{u}) (f : X ⟶ T) (_ : Smooth f) (kX : X₀ ⟶ X), IsPullback kX f₀ f j := by
  let f : D.glued ⟶ T := D.desc q hq
  have hf (i : D.J) : D.ι i ≫ f = q i := D.ι_desc q hq i
  -- the morphism `X₀ ⟶ X`
  have hcov : ⊤ ≤ ⨆ i, U i := hU.ge
  let kX : X₀ ⟶ D.glued :=
    X₀.topIso.inv ≫ glueOpensOfLE U (fun _ ↦ le_top) hcov (fun i ↦ k i ≫ D.ι i) hkt
  have hkX (i : D.J) : (U i).ι ≫ kX = k i ≫ D.ι i := by
    have e : (U i).ι ≫ X₀.topIso.inv = X₀.homOfLE le_top := by
      rw [← cancel_mono (⊤ : X₀.Opens).ι, Category.assoc, Scheme.toIso_inv_ι, Category.comp_id,
        Scheme.homOfLE_ι]
    rw [← Category.assoc, e]
    exact homOfLE_glueOpensOfLE U (fun _ ↦ le_top) hcov (fun i ↦ k i ≫ D.ι i) hkt i
  -- smoothness, on the open cover by the charts
  have hsm : Smooth f := IsZariskiLocalAtSource.of_openCover D.toGlueData.openCover fun i ↦ by
    change Smooth (D.ι i ≫ f)
    rw [hf]
    infer_instance
  -- the preimage of the `i`-th chart is `Uᵢ`
  have hpre (i : D.J) : kX ⁻¹ᵁ (D.ι i).opensRange = U i := by
    ext x
    refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun hx ↦ ⟨k i ⟨x, hx⟩, ?_⟩⟩
    · obtain ⟨l, hl⟩ := TopologicalSpace.Opens.mem_iSup.mp (hcov (Set.mem_univ x))
      have e : kX x = D.ι l (k l ⟨x, hl⟩) := by
        rw [← Scheme.Hom.comp_apply, ← hkX]
        rfl
      have hmem := D.mem_V_of_ι_eq (e.symm.trans hz.symm)
      have : (⟨x, hl⟩ : (U l).toScheme) ∈ k l ⁻¹ᵁ D.V l i := hmem
      rw [hV] at this
      exact this
    · rw [← Scheme.Hom.comp_apply, ← hkX]
      rfl
  have hQ (i : D.J) : IsPullback (U i).ι (k i) kX (D.ι i) := by
    let eY := IsOpenImmersion.isoOfRangeEq (D.ι i).opensRange.ι (D.ι i) (by simp)
    refine (isPullback_morphismRestrict kX (D.ι i).opensRange).flip.of_iso (X₀.isoOfEq (hpre i))
      (Iso.refl _) eY (Iso.refl _) (by simp) ?_ (by simp) (by simp [eY])
    rw [← cancel_mono (D.ι i), Category.assoc, IsOpenImmersion.isoOfRangeEq_hom_fac,
      morphismRestrict_ι, Category.assoc, ← hkX, Scheme.isoOfEq_hom_ι_assoc]
  refine ⟨D.glued, f, hsm, kX, Scheme.isPullback_of_openCover kX f₀ f j
    D.toGlueData.openCover fun i ↦ ?_⟩
  change IsPullback (pullback.snd kX (D.ι i)) (pullback.fst kX (D.ι i) ≫ f₀) (D.ι i ≫ f) j
  exact (hk i).of_iso (hQ i).isoPullback (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp)
    (by simp) (by simp [hf]) (by simp)

end SGA.SGA1.ExposeIII
