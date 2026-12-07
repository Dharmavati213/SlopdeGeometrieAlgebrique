/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXI.FormalPicardComparison
import SGA.SGA2.ExposeXII.PuncturedSpectrumComplete
import SGA.SGA2.ExposeXII.SectionDepth
import StacksFrontier.AlgebraicGeometry.SchemeIsoStructureSheafCohomology
import StacksFrontier.AlgebraicGeometry.SerreAffinenessCriterion.LongExactSequence
import StacksFrontier.AlgebraicGeometry.Thickenings.IdealSheafCohomologyTransfer
import StacksFrontier.RingTheory.Dualizing.LocalCohomologyNoetherian.Depth
import StacksFrontier.RingTheory.LocalCohomology.HigherDegree.PuncturedSpectrumSheafCohomology

/-!
# SGA 2, Exposé XII, §4: `H¹(U₀, Jⁿ/Jⁿ⁺¹) = 0`

Let `A` be a noetherian local ring and `J` a proper ideal, `U` the punctured spectrum of `A` and
`U₀ = V(J) ∩ U`. If `depth A/Jⁿ⁺¹ ≥ 2` and `depth A/Jⁿ⁺² ≥ 3`, then
`H¹(U₀, ℐⁿ⁺¹/ℐⁿ⁺²) = 0`, where `ℐ` is the ideal of `U₀` in `U`
(`layerCohomologyVanishes_puncturedι`).

The proof does not identify `ℐⁿ⁺¹/ℐⁿ⁺²`. Let `U_n = V(Jⁿ⁺¹) ∩ U`. The functions on `U_n` are
`A/Jⁿ⁺¹`, so every function on `U_n` extends to `U_{n+1}`; and `H¹(U_{n+1}, 𝒪) = H²_𝔪(A/Jⁿ⁺²) = 0`.
The long exact sequence of `0 → ℐⁿ⁺¹/ℐⁿ⁺² → 𝒪_{U_{n+1}} → 𝒪_{U_n} → 0` gives the result.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing Opposite TopologicalSpace

namespace SGA.SGA2.ExposeXII

open SGA.SGA2.ExposeXI
open Stacks.CohomologyVanishing
open Stacks.Coherent (idealPowerStageSucc idealPowerStageSucc_subschemeι)
open Stacks.Thickenings (IsFirstOrderThickening idealAddSheafOnSub idealModuleSheaf)
open Stacks.Algebraization (nthInfinitesimalNeighbourhood nthInfinitesimalNeighbourhoodι)

attribute [local instance] HasDerivedCategory.standard
attribute [local implicit_reducible] TopCat.Sheaf

/-- `Ext` of abelian sheaves on a topological space is computed in the universe of the sections. -/
local instance hasExtAbelianSheafLayer (Y : TopCat.{u}) :
    HasExt.{u} (TopCat.Sheaf AddCommGrpCat.{u} Y) :=
  hasExt_of_enoughInjectives _

section General

/-- For a short exact sequence `0 → F₁ → F₂ → F₃ → 0` of modules with `Γ(F₂) → Γ(F₃)` surjective
and `H¹(F₂) = 0`, `H¹(F₁) = 0`. -/
theorem isZero_hgroup_one_of_shortExact (X : Scheme.{u})
    {S : ShortComplex (SheafOfModules.{u} X.ringCatSheaf)} (hS : S.ShortExact)
    (h0 : Function.Surjective (S.g.val.app (op ⊤)))
    (h2 : IsZero (Hgroup X.ringCatSheaf ⊤ 1 S.X₂)) : IsZero (Hgroup X.ringCatSheaf ⊤ 1 S.X₁) := by
  let D := Stacks.SerreAffinenessCriterion.cohomologyDeltaFunctor X ⊤
  have hD := Stacks.CohomologyVanishing.isCohomologyDeltaFunctor_rightDerived X.ringCatSheaf ⊤
  have hepi : Epi ((secF X.ringCatSheaf ⊤).map S.g) := (AddCommGrpCat.epi_iff_surjective _).2 h0
  have : IsIso (hD.isoZero.hom.app S.X₂) := inferInstanceAs (IsIso (hD.isoZero.app S.X₂).hom)
  have : IsIso (hD.isoZero.hom.app S.X₃) := inferInstanceAs (IsIso (hD.isoZero.app S.X₃).hom)
  have hepi0 : Epi ((D.functor 0).map S.g) := by
    have hnat := hD.isoZero.hom.naturality S.g
    have hc : Epi ((D.functor 0).map S.g ≫ hD.isoZero.hom.app S.X₃) := by
      rw [hnat]
      exact epi_comp _ _
    have hc' := epi_comp ((D.functor 0).map S.g ≫ hD.isoZero.hom.app S.X₃)
      (inv (hD.isoZero.hom.app S.X₃))
    rwa [Category.assoc, IsIso.hom_inv_id, Category.comp_id] at hc'
  have hδ : D.δ hS 0 = 0 := by
    rw [← cancel_epi ((D.functor 0).map S.g), D.map_g_δ, comp_zero]
  have hmono : Mono ((D.functor 1).map S.f) :=
    (ShortComplex.exact_iff_mono (D.scδ₂ hS 0) hδ).1 (D.exact_δ₂ hS 0)
  have hf : (D.functor 1).map S.f = 0 := h2.eq_of_tgt _ _
  have key : IsZero ((D.functor 1).obj S.X₁) := by
    refine (IsZero.iff_id_eq_zero _).2 ?_
    rw [← cancel_mono ((D.functor 1).map S.f), hf, comp_zero, comp_zero]
  exact key

/-- Let `c : Z ⟶ Z'` be a first-order thickening such that every function on `Z` extends to `Z'`
and `H¹(Z', 𝒪) = 0`. Then the `H¹` of the ideal of `Z` vanishes. -/
theorem subsingleton_sheafH_one_idealAddSheafOnSub {Z Z' : Scheme.{u}} (c : Z ⟶ Z')
    (hc : IsFirstOrderThickening c) (h0 : Function.Surjective c.appTop)
    (h1 : IsZero (Hgroup Z'.ringCatSheaf ⊤ 1 (SheafOfModules.unit Z'.ringCatSheaf))) :
    Subsingleton (Sheaf.H.{u} (idealAddSheafOnSub c) 1) := by
  have := hc.1
  have : Epi (unitMap c) := epi_unitMap c
  let S : ShortComplex Z'.Modules :=
    ShortComplex.mk (kernel.ι (unitMap c)) (unitMap c) (kernel.condition (unitMap c))
  have hS : S.ShortExact := { exact := ShortComplex.exact_kernel (unitMap c) }
  have h := isZero_hgroup_one_of_shortExact Z' hS h0 h1
  have h' := (Stacks.Cohomology.ModuleComparison.isZero_schemeHgroupTop_iff_subsingleton_sheafH Z' 1
    (idealModuleSheaf c)).1 h
  exact (Stacks.Thickenings.cohomologyIdealAddSheafOnSubEquivOfIso c hc
    (Iso.refl _) 1).toEquiv.subsingleton_congr.2 h'

end General

section Local

/-- `H¹(U, 𝒪_U) = 0` for the punctured spectrum `U` of a noetherian local ring of depth `≥ 3`. -/
theorem eq_zero_sheafH_one_unit_puncturedSpectrum (B : Type u) [CommRing B] [IsLocalRing B]
    [IsNoetherianRing B] (hdepth : 3 ≤ Module.depth B (maximalIdeal B) B)
    (x : Sheaf.H.{u} ((SheafOfModules.toSheaf
      (Stacks.puncturedSpectrum B : Scheme).ringCatSheaf).obj
        (SheafOfModules.unit (Stacks.puncturedSpectrum B : Scheme).ringCatSheaf)) 1) : x = 0 := by
  open Stacks.LocalCohomology in
  refine eq_zero_sheafH_unit_puncturedSpectrum_of_isZero_localCohomologyWithSupportIn 1 le_rfl ?_ x
  have hm : maximalIdeal B • (⊤ : Submodule B (ModuleCat.of B B)) ≠ ⊤ := by
    change maximalIdeal B • (⊤ : Submodule B B) ≠ ⊤
    rw [smul_eq_mul, Ideal.mul_top]
    exact (maximalIdeal.isMaximal B).ne_top
  have h := Stacks.LocalCohomology.subsingleton_localCohomologyWithSupportIn_of_lt_depth.{u, u} B
    (maximalIdeal B) (ModuleCat.of B B) hm 2 (lt_of_lt_of_le (by norm_num) hdepth)
  rw [AlgebraicGeometry.zeroLocus_maximalIdeal_eq_singleton] at h
  exact ModuleCat.isZero_iff_subsingleton.2 h

variable (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] (J : Ideal A)

omit [IsNoetherianRing A] in
/-- The `n`-th infinitesimal neighbourhood `U_n` of `U₀` in `U` is the punctured spectrum of
`A/Jⁿ⁺¹`. -/
theorem nonempty_iso_thickening_puncturedSpectrum (n : ℕ) [Nontrivial (A ⧸ J ^ (n + 1))] :
    Nonempty ((Stacks.puncturedSpectrum (A ⧸ J ^ (n + 1)) : Scheme) ≅
      ((puncturedι A J).ker ^ (n + 1)).subscheme) := by
  obtain ⟨e, -⟩ := exists_iso_of_ker_eq ((puncturedι A J).ker ^ (n + 1)).subschemeι
    (specQuotient A (J ^ (n + 1)) ∣_ Stacks.puncturedSpectrum A) (by
      rw [Scheme.IdealSheafData.ker_subschemeι, ker_specQuotient_pow_restrict])
  have h := specQuotient_preimage_puncturedSpectrum A (J ^ (n + 1))
  exact ⟨(Scheme.isoOfEq _ h).symm ≪≫ e.symm⟩

/-- If `depth A/Jⁿ⁺¹ ≥ 3`, `H¹(U_n, 𝒪) = 0`. -/
theorem isZero_hgroup_one_thickening (n : ℕ) [Nontrivial (A ⧸ J ^ (n + 1))]
    (hdepth : 3 ≤ Module.depth (A ⧸ J ^ (n + 1)) (maximalIdeal (A ⧸ J ^ (n + 1)))
      (A ⧸ J ^ (n + 1))) :
    IsZero (Hgroup ((puncturedι A J).ker ^ (n + 1)).subscheme.ringCatSheaf ⊤ 1
      (SheafOfModules.unit ((puncturedι A J).ker ^ (n + 1)).subscheme.ringCatSheaf)) := by
  obtain ⟨e⟩ := nonempty_iso_thickening_puncturedSpectrum A J n
  refine (Stacks.Cohomology.ModuleComparison.isZero_schemeHgroupTop_iff_subsingleton_sheafH _ 1 _).2
    ⟨fun a b ↦ ?_⟩
  have h := Stacks.Cohomology.SchemeIso.eq_zero_sheafH_of_iso e 1
    (eq_zero_sheafH_one_unit_puncturedSpectrum _ hdepth)
  rw [h a, h b]

/-- If `depth A/Jⁿ⁺¹ ≥ 2`, every function on `U_n` extends to `U`. -/
theorem surjective_appTop_subschemeι (n : ℕ) [Nontrivial (A ⧸ J ^ (n + 1))]
    (hdepth : 2 ≤ Module.depth (A ⧸ J ^ (n + 1)) (maximalIdeal (A ⧸ J ^ (n + 1)))
      (A ⧸ J ^ (n + 1))) :
    Function.Surjective ((puncturedι A J).ker ^ (n + 1)).subschemeι.appTop := by
  obtain ⟨e, he⟩ := exists_ringEquiv_sections_nthInfinitesimalNeighbourhood A J n hdepth
  obtain ⟨ε, hε⟩ := exists_iso_of_ker_eq ((puncturedι A J).ker ^ (n + 1)).subschemeι
    (nthInfinitesimalNeighbourhoodι (puncturedι A J) n) (by
      rw [Scheme.IdealSheafData.ker_subschemeι,
        Stacks.Algebraization.ker_nthInfinitesimalNeighbourhoodι])
  intro z
  have hεi : IsIso ε.hom.appTop := inferInstanceAs (IsIso (ε.hom.app ⊤))
  have hεb : Function.Bijective ε.hom.appTop := ConcreteCategory.bijective_of_isIso _
  obtain ⟨y, rfl⟩ := hεb.2 z
  obtain ⟨q, rfl⟩ := e.surjective y
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
  refine ⟨(Stacks.puncturedSpectrum A).ι.appTop ((Scheme.ΓSpecIso (.of A)).inv a), ?_⟩
  rw [he]
  have key : ∀ g : ((puncturedι A J).ker ^ (n + 1)).subscheme ⟶
      (Stacks.puncturedSpectrum A).toScheme,
      g = ε.hom ≫ nthInfinitesimalNeighbourhoodι (puncturedι A J) n →
      ∀ b, g.appTop b = ε.hom.appTop
        ((nthInfinitesimalNeighbourhoodι (puncturedι A J) n).appTop b) := by
    rintro _ rfl b
    rw [Scheme.Hom.comp_appTop]
    rfl
  exact key _ hε.symm _

/-- **XII.4, vanishing of the layers**: let `A` be a noetherian local ring and `J` a proper ideal
with `depth A/Jⁿ⁺¹ ≥ 2` and `depth A/Jⁿ⁺² ≥ 3`. Then `H¹(U₀, ℐⁿ⁺¹/ℐⁿ⁺²) = 0`, `ℐ` being the ideal
of `U₀ = V(J) ∩ U` in the punctured spectrum `U` of `A`. -/
theorem layerCohomologyVanishes_puncturedι (n : ℕ) (hJ : J ≠ ⊤)
    (h2 : 2 ≤ Module.depth A (maximalIdeal A) (A ⧸ J ^ (n + 1)))
    (h3 : 3 ≤ Module.depth A (maximalIdeal A) (A ⧸ J ^ (n + 1 + 1))) :
    LayerCohomologyVanishes (puncturedι A J).ker n 1 := by
  have hnt (m : ℕ) : Nontrivial (A ⧸ J ^ (m + 1)) :=
    Ideal.Quotient.nontrivial_iff.mpr fun h ↦ hJ <|
      eq_top_iff.mpr (h.ge.trans (Ideal.pow_le_self m.succ_ne_zero))
  have hnt1 := hnt n
  have hnt2 := hnt (n + 1)
  rw [← depth_quotient_eq] at h2 h3
  refine subsingleton_sheafH_one_idealAddSheafOnSub
    (idealPowerStageSucc (puncturedι A J).ker n)
    (isFirstOrderThickening_idealPowerStageSucc n) ?_
    (isZero_hgroup_one_thickening A J (n + 1) h3)
  intro z
  obtain ⟨a, ha⟩ := surjective_appTop_subschemeι A J n h2 z
  refine ⟨((puncturedι A J).ker ^ (n + 1 + 1)).subschemeι.appTop a, ?_⟩
  have key : ∀ g : ((puncturedι A J).ker ^ (n + 1)).subscheme ⟶
      (Stacks.puncturedSpectrum A).toScheme,
      idealPowerStageSucc (puncturedι A J).ker n ≫
        ((puncturedι A J).ker ^ (n + 1 + 1)).subschemeι = g →
      (idealPowerStageSucc (puncturedι A J).ker n).appTop
        (((puncturedι A J).ker ^ (n + 1 + 1)).subschemeι.appTop a) = g.appTop a := by
    rintro _ rfl
    rw [Scheme.Hom.comp_appTop]
    rfl
  exact (key _ (idealPowerStageSucc_subschemeι _ n)).trans ha

end Local

end SGA.SGA2.ExposeXII
