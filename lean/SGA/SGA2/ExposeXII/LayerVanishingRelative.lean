/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXII.RelativeEffectiveLefschetz
import SGA.SGA2.ExposeXII.SectionDepth
import StacksFrontier.AlgebraicGeometry.Morphisms.Support.TestModuleStalk

/-!
# SGA 2, Exposé XII, the last sentence of 4.9 b)

Let `f : X → W` be proper and flat, `W` affine and noetherian, `L` ample on `X`, `t` a section of `L` that is regular on
every fibre, and `X₀ = V(t)`, with ideal `ℐ`.

* `layerCohomologyVanishes_zeroScheme_iff_isZero_Hgroup`: `Hⁱ(X₀, ℐⁿ⁺¹/ℐⁿ⁺²)` is zero if and only if
  `Hⁱ(X₀, 𝒪_{X₀}(-n-1))` is. (For `X` over a field, this is in `SectionDepth`.)
* `exists_layerCohomologyVanishes_of_relativeDepth`: if the fibres of `X₀ → W` have depth `≥ 3` at their closed points,
  these groups are zero for `n` large and `i = 1, 2`.
* `exists_picardRestrictionsBijective_zeroScheme_of_relativeDepth`: the last sentence of **XII.4.9 b)**.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing Opposite

namespace SGA.SGA2.ExposeXII

open SGA.SGA2.ExposeXI
open Stacks.Coherent (idealPowerStageSucc)
open Stacks.Divisors (twistPow)
open Stacks.Algebraization (tensorPowScheme sheafDepthAt)

attribute [local instance] HasDerivedCategory.standard
attribute [local implicit_reducible] TopCat.Sheaf

section Layer

variable {X : Scheme.{u}}

/-- The ideal of a first-order thickening `j : Z ⟶ Z'` has no cohomology in degree `i` as a sheaf on `Z` if and only if it
has none as a module on `Z'`. -/
theorem subsingleton_sheafH_idealAddSheafOnSub_iff_isZero_Hgroup {Z Z' : Scheme.{u}} (j : Z ⟶ Z')
    (hj : Stacks.Thickenings.IsFirstOrderThickening j) (i : ℕ) :
    Subsingleton (letI := hasExtAbelianSheaf Z.toTopCat;
      Sheaf.H (Stacks.Thickenings.idealAddSheafOnSub j) i) ↔
    IsZero (Hgroup Z'.ringCatSheaf ⊤ i (Stacks.Thickenings.idealModuleSheaf j)) := by
  refine Iff.trans (Stacks.Thickenings.cohomologyIdealAddSheafOnSubEquivOfIso j hj
    (Iso.refl _) i).toEquiv.subsingleton_congr ?_
  exact (Stacks.Cohomology.ModuleComparison.isZero_schemeHgroupTop_iff_subsingleton_sheafH Z' i
    (Stacks.Thickenings.idealModuleSheaf j)).symm

/-- `Hⁱ(Y, ℐⁿ⁺¹/ℐⁿ⁺²) = 0` if and only if the restriction of `ℐⁿ⁺¹` to `Y`, read as a module on `X`, has no cohomology in
degree `i`. -/
theorem layerCohomologyVanishes_iff_isZero_Hgroup (Y : X.IdealSheafData) (n i : ℕ) :
    LayerCohomologyVanishes Y n i ↔
      IsZero (Hgroup X.ringCatSheaf ⊤ i ((Scheme.Modules.pushforward (Y ^ 1).subschemeι).obj
        ((Scheme.Modules.pullback (Y ^ 1).subschemeι).obj (idealModulePow Y (n + 1))))) := by
  obtain ⟨e⟩ := nonempty_layerKernel_iso Y n
  let j := idealPowerStageSucc Y n
  let M : (Y ^ (n + 1 + 1)).subscheme.Modules := Stacks.Thickenings.idealModuleSheaf j
  have hj : Stacks.Thickenings.IsFirstOrderThickening j := Stacks.Thickenings.isFirstOrderThickening_inclusion_pow Y n _
  have : IsClosedImmersion j := hj.1
  have hM : M.IsQuasicoherent := Stacks.AlgebraicGeometry.ClosedImmersionTFAE.isQuasicoherent_idealSheaf j
  refine (subsingleton_sheafH_idealAddSheafOnSub_iff_isZero_Hgroup j hj i).trans ?_
  refine (Stacks.AffineCohomologyPushforward.cohomologyPushforwardIsoApp (Y ^ (n + 1 + 1)).subschemeι i
    M).isZero_iff.trans ?_
  exact ((Hfunctor X.ringCatSheaf ⊤ i).mapIso (pushforwardIdealIso Y n ≪≫ e)).isZero_iff

variable (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L] (t : Γ(L, ⊤))

/-- If `t` is a regular section of `L`, with zero scheme `X₀` and ideal `ℐ`, then `Hⁱ(X₀, ℐⁿ⁺¹/ℐⁿ⁺²)` is zero if and only
if `Hⁱ(X₀, 𝒪_{X₀}(-n-1))` is. -/
theorem layerCohomologyVanishes_zeroScheme_iff_isZero_Hgroup
    (ht : Mono (Stacks.EnriquesSeveriZariski.sectionHom L t)) (n i : ℕ) :
    LayerCohomologyVanishes (zeroScheme X L t) n i ↔
      IsZero (Hgroup X.ringCatSheaf ⊤ i
        (twistPow L (quotientModule (zeroScheme X L t)) (-((n + 1 : ℕ) : ℤ)))) := by
  obtain ⟨e⟩ := nonempty_idealModulePow_zeroScheme_iso L t ht (n + 1)
  obtain ⟨e'⟩ := nonempty_pushforward_pullback_iso_twistPow L (zeroScheme X L t) (-((n + 1 : ℕ) : ℤ))
  refine (layerCohomologyVanishes_iff_isZero_Hgroup (zeroScheme X L t) n i).trans ?_
  let Φ : X.Modules ⥤ X.Modules := Scheme.Modules.pullback (zeroScheme X L t ^ 1).subschemeι ⋙
    Scheme.Modules.pushforward (zeroScheme X L t ^ 1).subschemeι
  exact ((Hfunctor X.ringCatSheaf ⊤ i).mapIso (Φ.mapIso e ≪≫ e')).isZero_iff

end Layer

section Stalk

variable {X : Scheme.{u}} (J : X.IdealSheafData)

/-- The stalk of `ι_*𝒪_Z` at a point of `Z = V(J)` is `𝒪_x/J_x`. -/
theorem nonempty_linearEquiv_stalk_pushforward_unit (z : J.subscheme) :
    Nonempty ((((Scheme.Modules.pushforward J.subschemeι).obj
      (Stacks.Ample.unitModule J.subscheme)).presheaf.stalk (J.subschemeι z)) ≃ₗ[X.presheaf.stalk (J.subschemeι z)]
        (X.presheaf.stalk (J.subschemeι z) ⧸ IdealSheafData.stalk J (J.subschemeι z))) := by
  let B := X.presheaf.stalk (J.subschemeι z)
  let C := J.subscheme.presheaf.stalk z
  let σ : B →+* C := (J.subschemeι.stalkMap z).hom
  have hσ : Function.Surjective σ := J.subschemeι.stalkMap_surjective z
  have hker : RingHom.ker σ = IdealSheafData.stalk J (J.subschemeι z) :=
    IdealSheafData.ker_stalkMap_subschemeι J z
  let G := (Scheme.Modules.pushforward J.subschemeι).obj (Stacks.Ample.unitModule J.subscheme)
  let α : G.presheaf.stalk (J.subschemeι z) ≃+ C :=
    (pushforwardStalkAddEquiv J.subschemeι (Stacks.Ample.unitModule J.subscheme) z).trans
      (Stacks.Ample.unitStalkEquiv J.subscheme z).toAddEquiv
  have hα : ∀ (b : B) (m : G.presheaf.stalk (J.subschemeι z)), α (b • m) = σ b * α m := fun b m ↦
    (congrArg (Stacks.Ample.unitStalkEquiv J.subscheme z)
      (pushforwardStalkAddEquiv_smul J.subschemeι (Stacks.Ample.unitModule J.subscheme) z b m)).trans
      ((Stacks.Ample.unitStalkEquiv J.subscheme z).map_smul _ _)
  let β : (B ⧸ IdealSheafData.stalk J (J.subschemeι z)) ≃+ C :=
    ((Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hσ)).toAddEquiv
  have hβ : ∀ (b : B) (m : B ⧸ IdealSheafData.stalk J (J.subschemeι z)), β (b • m) = σ b * β m := by
    intro b m
    obtain ⟨m, rfl⟩ := Ideal.Quotient.mk_surjective m
    exact map_mul σ b m
  exact ⟨{ toFun := fun m ↦ β.symm (α m)
           invFun := fun m ↦ α.symm (β m)
           left_inv := fun m ↦ by simp
           right_inv := fun m ↦ by simp
           map_add' := fun m m' ↦ by simp
           map_smul' := fun b m ↦ β.injective (by
            rw [AddEquiv.apply_symm_apply, RingHom.id_apply, hβ, AddEquiv.apply_symm_apply, hα]) }⟩

end Stalk

section Relative

variable {X W : Scheme.{u}} (f : X ⟶ W) [Flat f] [IsLocallyNoetherian X] [IsLocallyNoetherian W]

/-- If `X → W` is flat and the ideal of `X₀` is generated, at each point, by one element that is regular on the fibre,
then `ι_*𝒪_{X₀}` is flat over `W`. -/
theorem IsRegularOnFibres.isFlatOver_pushforward_unit {J : X.IdealSheafData} (h : IsRegularOnFibres f J) :
    IsFlatOver f.toLRSHom.toShHom
      ((Scheme.Modules.pushforward J.subschemeι).obj (Stacks.Ample.unitModule J.subscheme)) := by
  refine isFlatOver_of_stalk (f := f) _ fun x ↦ ?_
  by_cases hx : x ∈ Set.range J.subschemeι
  · obtain ⟨z, rfl⟩ := hx
    have hz : J.subschemeι z ∈ J.support := by
      rw [← SetLike.mem_coe, ← Scheme.IdealSheafData.range_subschemeι]
      exact ⟨z, rfl⟩
    obtain ⟨a, ha, -, -, -, hflat⟩ := h.exists_generator hz
    obtain ⟨e⟩ := nonempty_linearEquiv_stalk_pushforward_unit J z
    exact Or.inr ⟨a, 1, hflat, ⟨(e.trans (Submodule.quotEquivOfEq _ _ ha)).trans
      (LinearEquiv.funUnique (Fin 1) _ _).symm⟩⟩
  · exact Or.inl (subsingleton_stalk_pushforward_of_notMem_range J.subschemeι _ x hx)

end Relative

section Main

variable {X W : Scheme.{u}} [IsAffine W] [IsLocallyNoetherian W] (f : X ⟶ W) [IsProper f] [Flat f]
  (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L] (hL : Stacks.Ample.IsAmple X L)
  (t : Γ(L, ⊤)) (ht : IsRegularOnFibres f (zeroScheme X L t))

omit [IsAffine W] in
include ht in
/-- A section that is regular on the fibres is regular: `𝒪_X → L` is injective. -/
theorem mono_sectionHom_of_isRegularOnFibres : Mono (Stacks.EnriquesSeveriZariski.sectionHom L t) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : L.IsQuasicoherent := Stacks.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule L
  refine Stacks.AlgebraicGeometry.AssociatedPointsMono.mono_of_stalk_injective_on_associatedPoints
    (F := Stacks.Ample.unitModule X) (Stacks.EnriquesSeveriZariski.sectionHom L t) fun x ↦ ?_
  by_cases hx : x ∈ Stacks.Divisors.associatedPoints (Stacks.Ample.unitModule X)
  · exact Or.inl (Stacks.EnriquesSeveriZariski.bijective_stalkLinearMap_sectionHom _ _
      (Stacks.Algebraization.mem_nonvanishingOpen_of_notMem_support_zeroScheme L _ (ht.notMem_support x hx))).injective
  · exact Or.inr hx

include hL ht in
/-- The last sentence of **XII.4.9 b)**, first half: let `f : X → W` be proper and flat, `W` affine and noetherian, `L`
ample on `X`, `t ∈ Γ(X, L)` regular on every fibre, and `X₀ = V(t)`. If the fibres of `X₀ → W` have depth `≥ 3` at their
closed points, then `Hⁱ(X₀, 𝒪_{X₀}(-n)) = 0` for `i = 1, 2` and `n` large.

The groups are written `Hⁱ(X₀, ℐⁿ⁺¹/ℐⁿ⁺²)`. Compared with SGA: `W` is affine (in SGA: noetherian); `f` is proper with an
ample module (in SGA: projective). -/
theorem exists_layerCohomologyVanishes_of_relativeDepth
    (hdepth₀ : HasRelativeDepthGT ((zeroScheme X L t).subschemeι ≫ f)
      (Stacks.Ample.unitModule (zeroScheme X L t).subscheme) 2) :
    ∃ m : ℕ, ∀ n ≥ m, LayerCohomologyVanishes (zeroScheme X L t) n 1 ∧
      LayerCohomologyVanishes (zeroScheme X L t) n 2 := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  let I := zeroScheme X L t
  let G : X.Modules := quotientModule I
  have : SheafOfModules.IsCoherent G :=
    ClosedImmersionCoherentImage.isCoherent_pushforward_unit (I ^ 1).subschemeι
  have hpow : I ^ 1 = I := pow_one I
  have hflat : IsFlatOver f.toLRSHom.toShHom G := by
    have h1 : IsRegularOnFibres f (I ^ 1) := hpow.symm ▸ ht
    exact h1.isFlatOver_pushforward_unit
  have hd : HasRelativeDepthGT ((I ^ 1).subschemeι ≫ f) (Stacks.Ample.unitModule (I ^ 1).subscheme) 2 := by
    let P (J : X.IdealSheafData) : Prop :=
      HasRelativeDepthGT (J.subschemeι ≫ f) (Stacks.Ample.unitModule J.subscheme) 2
    have h1 : P I := hdepth₀
    exact (hpow.symm ▸ h1 : P (I ^ 1))
  have hdepth : HasRelativeDepthGT f G 2 := fun s z hz ↦ by
    rw [sheafDepthAt_pullback_fiberι]
    refine lt_of_lt_of_le ?_ (hd.le_sheafFibreDepth_pushforward (I ^ 1).subschemeι _ f s z hz)
    norm_num
  obtain ⟨m₀, hm₀⟩ := exists_isZero_Hgroup_twistPow_of_relativeDepth f L hL G hflat 2 hdepth
  have hmono := mono_sectionHom_of_isRegularOnFibres f L t ht
  refine ⟨(-m₀).toNat, fun n hn ↦ ?_⟩
  have hle : -((n + 1 : ℕ) : ℤ) ≤ m₀ := by
    have := Int.self_le_toNat (-m₀)
    push_cast
    omega
  exact ⟨(layerCohomologyVanishes_zeroScheme_iff_isZero_Hgroup L t hmono n 1).2 (hm₀ _ hle 1 (by norm_num)),
    (layerCohomologyVanishes_zeroScheme_iff_isZero_Hgroup L t hmono n 2).2 (hm₀ _ hle 2 le_rfl)⟩

attribute [local instance] nontrivial_stalk_fibre

include hL ht in
/-- The last sentence of **XII.4.9 b)**: in the situation of `picardRestrictionsBijective_zeroScheme_of_relativeDepth`, if
the fibres of `X₀ → W` have depth `≥ 3` at their closed points, there is an `m` such that `Pic(X) → Pic(X_n)` is bijective
for all `n ≥ m`.

Compared with SGA: as for `picardRestrictionsBijective_zeroScheme_of_relativeDepth`. -/
theorem exists_picardRestrictionsBijective_zeroScheme_of_relativeDepth
    (hdepth : HasRelativeDepthGT f (Stacks.Ample.unitModule X) 2)
    (hdepth₀ : HasRelativeDepthGT ((zeroScheme X L t).subschemeι ≫ f)
      (Stacks.Ample.unitModule (zeroScheme X L t).subscheme) 2)
    (hpara : ∀ x : X, x ∉ (zeroScheme X L t).support → (∀ y : X, x ⤳ y → f y = f x → y = x) →
      IsParafactorial (X.presheaf.stalk x ⧸ (maximalIdeal (W.presheaf.stalk (f x))).map (f.stalkMap x).hom)) :
    haveI := isNoetherian_of_isProper_of_isAffine f
    ∃ m : ℕ, PicardRestrictionsBijective (zeroScheme X L t) m := by
  have := isNoetherian_of_isProper_of_isAffine f
  obtain ⟨m, hm⟩ := exists_layerCohomologyVanishes_of_relativeDepth f L hL t ht hdepth₀
  exact ⟨m, picardRestrictionsBijective_zeroScheme_of_relativeDepth f L hL t ht hdepth m hm hpara⟩

end Main

end SGA.SGA2.ExposeXII
