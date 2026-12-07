/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXII.DepthVanishingIff
import SGA.SGA2.ExposeXII.LayerCohomology
import SGA.SGA2.ExposeXII.PicardLefschetz
import StacksFrontier.AlgebraicGeometry.AmpleSectionConnected.SectionPower
import StacksFrontier.AlgebraicGeometry.ClosedImmersionCoherentImage.Basic

/-!
# SGA 2, Exposé XII, 3.6: depth from the cohomology of the hyperplane section

Let `X` be proper over a field, `L` ample, `t` a regular section of `L` and `X₀ = V(t)`, with
`depth 𝒪_{X,x} ≥ 2` at the closed points of `X`. SGA says that `H¹(X₀, 𝒪_{X₀}(-n)) = 0` for all
`n > 0` forces `depth 𝒪_{X,x} ≥ 3` at the closed points of `X₀`. This is
`three_le_depth_of_layerCohomologyVanishes`: it applies XII.1.4 (`depthVanishingStatement`, with
`n = 1`) to the sheaf `ι_* 𝒪_{X₀}`. So XII.3.6 holds as SGA states it
(`picardLefschetz_zeroScheme`); `SGA.SGA2.ExposeXII.PicardLefschetz` had the depth as a hypothesis.

`layerCohomologyVanishes_zeroScheme_iff` says that the condition on the layers `ℐⁿ⁺¹/ℐⁿ⁺²` used in
SGA 2 XI is the vanishing of the cohomology of `𝒪_{X₀}(-n-1)`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite IsLocalRing MonoidalCategory

namespace SGA.SGA2.ExposeXII

open SGA.SGA2.ExposeXI
open Stacks.Algebraization (sheafDepthAt)
open Stacks.Divisors (twistPow)
open Stacks.SheafOfModules.Invertible (sectionPow' sectionsDegreeOne tensorPowerModule')

attribute [local instance] HasDerivedCategory.standard

variable {X : Scheme.{u}} (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L] (t : Γ(L, ⊤))

/-- The ideal of `V(t^m)` is `L^{⊗ -m}`, for a regular section `t` of `L`. -/
theorem nonempty_idealModulePow_zeroScheme_iso
    (ht : Mono (Stacks.EnriquesSeveriZariski.sectionHom L t)) (m : ℕ) :
    Nonempty (idealModulePow (zeroScheme X L t) m ≅
      Stacks.Algebraization.tensorPowScheme X L (-(m : ℤ))) := by
  have : AlgebraicGeometry.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property L :=
    Stacks.RelativeVeryAmple.stacksIsInvertible X L
  set s : L.sections := (Stacks.NonvanishingSpelling.sectionsEquiv X L).symm t with hs
  have hst : s.eval (op ⊤) = t := (Stacks.NonvanishingSpelling.sectionsEquiv X L).apply_symm_apply t
  have hreg := Stacks.AmpleSectionConnected.isRegularSection_sectionPow' L s ht m
  have e := Stacks.AmpleSectionConnected.idealSheafIsoTensorPowerNeg L (1 * m) _ hreg
  have h := (zeroScheme_sectionPow'_degreeOne L (s.eval (op ⊤)) m).trans
    (congrArg (fun z : Γ(L, ⊤) ↦ zeroScheme X L z ^ m) hst)
  have hm : -((1 * m : ℕ) : ℤ) = -(m : ℤ) := by simp
  have e' : Stacks.Divisors.idealSheafOfModules (zeroScheme X L t ^ m) ≅
      tensorPowerModule' L (-(m : ℤ)) :=
    eqToIso (congrArg Stacks.Divisors.idealSheafOfModules h.symm) ≪≫ e ≪≫
      eqToIso (congrArg (tensorPowerModule' L) hm)
  exact ⟨e'⟩

/-- The direct image `ι_* 𝒪_Y` of the structure sheaf of `Y = V(ℐ)` (written `V(ℐ¹)`). -/
noncomputable abbrev quotientModule (Y : X.IdealSheafData) : X.Modules :=
  (Scheme.Modules.pushforward (Y ^ 1).subschemeι).obj (Stacks.Ample.unitModule (Y ^ 1).subscheme)

/-- `ι_* ι^* (L^{⊗ j})` is the twist `ι_* 𝒪_Y ⊗ L^{⊗ j}`. -/
theorem nonempty_pushforward_pullback_iso_twistPow (Y : X.IdealSheafData) (j : ℤ) :
    Nonempty ((Scheme.Modules.pushforward (Y ^ 1).subschemeι).obj
      ((Scheme.Modules.pullback (Y ^ 1).subschemeι).obj
        (Stacks.Algebraization.tensorPowScheme X L j)) ≅
      twistPow L (quotientModule Y) j) := by
  let i := (Y ^ 1).subschemeι
  let M : X.Modules := Stacks.Algebraization.tensorPowScheme X L j
  let pf := Stacks.AffineProjectionFormula.closedImmersionProjectionFormulaIso i
    (Stacks.Ample.unitModule (Y ^ 1).subscheme) M
  let lu := Stacks.SheafOfModules.Invertible.tensorProductLeftUnitor (Y ^ 1).subscheme.presheaf
    (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf (Y ^ 1).subscheme)
    ((Scheme.Modules.pullback i).obj M)
  exact ⟨(Scheme.Modules.pushforward i).mapIso lu.symm ≪≫ pf.symm⟩

/-- In an abelian category, an epimorphism is the cokernel of its kernel. -/
theorem nonempty_cokernel_kernelι_iso {C : Type*} [Category C] [Abelian C] {A B : C} (u : A ⟶ B)
    (hu : Epi u) : Nonempty (cokernel (kernel.ι u) ≅ B) := by
  have : Epi (Abelian.factorThruCoimage u) :=
    epi_of_epi_fac (Abelian.coimage.fac u)
  exact ⟨@asIso _ _ _ _ (Abelian.factorThruCoimage u) (isIso_of_mono_of_epi _)⟩

/-- Let `G` be a quotient of `𝒪_X` by an invertible ideal `K`. At a point `y` where `K` is contained
in the maximal ideal, `depth G_y + 1 = depth 𝒪_{X,y}`. -/
theorem sheafDepthAt_add_one_of_epi [IsLocallyNoetherian X] {G : X.Modules}
    (u : Stacks.Ample.unitModule X ⟶ G) (hu : Epi u) (N : X.Modules)
    [Stacks.Ample.IsInvertibleModule X N] (e : kernel u ≅ N) {y : X}
    (hy : ∀ w : (kernel u).presheaf.stalk y, Stacks.Ample.unitStalkEquiv X y
      (stalkLinearMap _ _ (kernel.ι u) y w) ∈ maximalIdeal (X.presheaf.stalk y)) :
    sheafDepthAt G y + 1 = Module.depth (X.presheaf.stalk y) (maximalIdeal (X.presheaf.stalk y))
      (X.presheaf.stalk y) := by
  obtain ⟨c⟩ := nonempty_cokernel_kernelι_iso (C := X.Modules) u hu
  rw [← sheafDepthAt_congr c y]
  set R := X.presheaf.stalk y
  obtain ⟨V, hyV, v, hv⟩ := Stacks.InvertibleStalk.exists_germ_isStalkBasis N y
  let eN : (kernel u).presheaf.stalk y ≃ₗ[R] N.presheaf.stalk y :=
    LinearEquiv.ofBijective (stalkLinearMap _ _ e.hom y)
      (Stacks.EnriquesSeveriZariski.bijective_stalkLinearMap_of_inverse _ _
        e.hom_inv_id e.inv_hom_id y)
  let a : R ≃ₗ[R] (kernel u).presheaf.stalk y := hv.coord.symm.trans eN.symm
  let b : R ≃ₗ[R] (Stacks.Ample.unitModule X).presheaf.stalk y :=
    (Stacks.Ample.unitStalkEquiv X y).symm
  set g := stalkLinearMap _ _ (kernel.ι u) y with hg
  set r : R := Stacks.Ample.unitStalkEquiv X y (g (a 1)) with hr
  have hga : g (a 1) = b r := (LinearEquiv.symm_apply_apply _ _).symm
  have hinj : Function.Injective g :=
    (AlgebraicGeometry.SheafOfModules.mono_iff_injective_stalkMap (O := X.ringCatSheaf) _).mp
      (inferInstanceAs (Mono (kernel.ι u))) y
  have hreg : IsSMulRegular R r := by
    intro p q hpq
    have key (p : R) : g (a p) = b (r * p) := by
      rw [show a p = p • a 1 by rw [← map_smul, smul_eq_mul, mul_one], map_smul, hga, ← map_smul,
        smul_eq_mul, mul_comm]
    exact a.injective (hinj (by rw [key, key]; exact congrArg b hpq))
  have key := Module.depth_tensorProduct_cokernel_add_one (T := R) (maximalIdeal R) a b g
    (stalkLinearMap _ _ (cokernel.π (kernel.ι u)) y)
    (Scheme.Modules.surjective_stalkLinearMap_cokernelπ (kernel.ι u) y)
    (LinearMap.exact_iff.mpr
      (Scheme.Modules.range_stalkLinearMap_eq_ker_cokernelπ (kernel.ι u) y).symm)
    r hga (hy _) hreg
  refine Eq.trans ?_ key
  exact congrArg (· + 1) (Module.depth_eq_depth_of_linearEquiv _ (TensorProduct.rid R _).symm)

/-- At a point where the ideal `K` is not contained in the maximal ideal, the quotient of `𝒪_X` by
`K` has infinite depth (its stalk is zero). -/
theorem sheafDepthAt_eq_top_of_epi {G : X.Modules} (u : Stacks.Ample.unitModule X ⟶ G)
    (hu : Epi u) {y : X} (w : (kernel u).presheaf.stalk y)
    (hw : IsUnit (Stacks.Ample.unitStalkEquiv X y (stalkLinearMap _ _ (kernel.ι u) y w))) :
    sheafDepthAt G y = ⊤ := by
  obtain ⟨c⟩ := nonempty_cokernel_kernelι_iso (C := X.Modules) u hu
  rw [← sheafDepthAt_congr c y]
  have hker := Scheme.Modules.range_stalkLinearMap_eq_ker_cokernelπ (kernel.ι u) y
  have hsub : Subsingleton ((cokernel (kernel.ι u)).presheaf.stalk y) := by
    refine subsingleton_of_forall_eq 0 fun z ↦ ?_
    obtain ⟨z, rfl⟩ := Scheme.Modules.surjective_stalkLinearMap_cokernelπ (kernel.ι u) y z
    rw [← LinearMap.mem_ker, ← hker]
    obtain ⟨q, hq⟩ := hw
    refine ⟨(Stacks.Ample.unitStalkEquiv X y z * ↑q⁻¹) • w, ?_⟩
    refine (Stacks.Ample.unitStalkEquiv X y).injective ?_
    rw [map_smul, map_smul, ← hq, smul_eq_mul, mul_assoc, Units.inv_mul, mul_one]
  exact Module.depth_eq_top_of_subsingleton _

/-- `𝒪_X → i_* 𝒪_Z` is an epimorphism for a closed immersion `i`. -/
theorem epi_unitMap {Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] : Epi (unitMap i) :=
  modules_epi_of_surjective_affine _ fun U z ↦ by
    obtain ⟨a, ha⟩ := Scheme.Hom.app_surjective i U U.2 z
    exact ⟨a, ha⟩

/-- The germ at `y` of a local section `s` of the ideal of `Y`, read in `𝒪_{X,y}`. -/
theorem unitStalkEquiv_germ_kernelι (Y : X.IdealSheafData) {y : X} (U : X.Opens) (hy : y ∈ U)
    (s : Γ(idealModulePow Y 1, U)) (a : Γ(X, U))
    (hs : (kernel.ι (unitMap (Y ^ 1).subschemeι)).app U s = a) :
    Stacks.Ample.unitStalkEquiv X y (stalkLinearMap _ _ (kernel.ι (unitMap (Y ^ 1).subschemeι)) y
      ((idealModulePow Y 1).presheaf.germ U y hy s)) = X.presheaf.germ U y hy a := by
  have h1 := AlgebraicGeometry.stalkLinearMap_germ (idealModulePow Y 1) _
    (kernel.ι (unitMap (Y ^ 1).subschemeι)) U y hy s
  refine (congrArg _ h1).trans ?_
  refine (Stacks.Ample.unitStalkFun_germ X y U hy _).trans ?_
  exact congrArg (X.presheaf.germ U y hy) hs

/-- At a point of `Y` the ideal of `Y` is contained in the maximal ideal. -/
theorem unitStalkEquiv_kernelι_mem (Y : X.IdealSheafData) {y : X} (hy : y ∈ Y.support)
    (w : (idealModulePow Y 1).presheaf.stalk y) :
    Stacks.Ample.unitStalkEquiv X y
      (stalkLinearMap _ _ (kernel.ι (unitMap (Y ^ 1).subschemeι)) y w) ∈
        maximalIdeal (X.presheaf.stalk y) := by
  obtain ⟨W, hyW, s, rfl⟩ := (idealModulePow Y 1).presheaf.exists_germ_eq w
  obtain ⟨U, hU, hyU, hUW⟩ := exists_isAffineOpen_mem_and_subset hyW
  have hle : U ≤ W := hUW
  obtain ⟨a, ha⟩ : ∃ a : Γ(X, U), (kernel.ι (unitMap (Y ^ 1).subschemeι)).app U
    ((idealModulePow Y 1).presheaf.map (homOfLE hle).op s) = a := ⟨_, rfl⟩
  have hmem : a ∈ Y.ideal ⟨U, hU⟩ := by
    have h := kernelι_app_mem Y 1 ⟨U, hU⟩
      ((idealModulePow Y 1).presheaf.map (homOfLE hle).op s)
    rw [pow_one] at h
    rwa [← ha]
  rw [← (idealModulePow Y 1).presheaf.germ_res_apply (homOfLE hle) y hyU s,
    unitStalkEquiv_germ_kernelι Y U hyU _ a ha]
  have hz := (Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨U, hU⟩) hyU).mp hy
  rw [Scheme.mem_zeroLocus_iff] at hz
  rw [mem_maximalIdeal, mem_nonunits_iff, ← Scheme.mem_basicOpen]
  exact hz _ hmem

/-- Off `Y` some germ of a section of the ideal of `Y` is a unit. -/
theorem exists_isUnit_unitStalkEquiv_kernelι (Y : X.IdealSheafData) {y : X} (hy : y ∉ Y.support) :
    ∃ w : (idealModulePow Y 1).presheaf.stalk y, IsUnit (Stacks.Ample.unitStalkEquiv X y
      (stalkLinearMap _ _ (kernel.ι (unitMap (Y ^ 1).subschemeι)) y w)) := by
  obtain ⟨U, hU, hyU, -⟩ := exists_isAffineOpen_mem_and_subset (show y ∈ (⊤ : X.Opens) from trivial)
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨U, hU⟩) hyU,
    Scheme.mem_zeroLocus_iff] at hy
  push Not at hy
  obtain ⟨a, ha, hya⟩ := hy
  obtain ⟨s, hs⟩ := (exists_kernelι_app_eq_iff Y 1 ⟨U, hU⟩ a).mpr (by rw [pow_one]; exact ha)
  refine ⟨(idealModulePow Y 1).presheaf.germ U y hyU s, ?_⟩
  rw [unitStalkEquiv_germ_kernelι Y U hyU s a hs]
  exact (Scheme.mem_basicOpen _ _ _ hyU).mp hya

variable (k : Type u) [Field k] (f : X ⟶ Spec (.of k)) [IsProper f]

omit [IsProper f] in
/-- **SGA's `𝒪_{X₀}(-n-1)`.** For a regular section `t` of `L` with zero scheme `X₀`,
`LayerCohomologyVanishes X₀ n i` (the vanishing of `Hⁱ(X₀, ℐⁿ⁺¹/ℐⁿ⁺²)`) is the vanishing of
`Hⁱ(X, ι_* 𝒪_{X₀} ⊗ L^{⊗ -(n+1)})`, that is of `Hⁱ(X₀, 𝒪_{X₀}(-n-1))`. -/
theorem layerCohomologyVanishes_zeroScheme_iff
    (ht : Mono (Stacks.EnriquesSeveriZariski.sectionHom L t)) (n i : ℕ) :
    LayerCohomologyVanishes (zeroScheme X L t) n i ↔
      IsZero (cohomologyOverField k f
        (twistPow L (quotientModule (zeroScheme X L t)) (-((n + 1 : ℕ) : ℤ))) i) := by
  obtain ⟨e⟩ := nonempty_idealModulePow_zeroScheme_iso L t ht (n + 1)
  obtain ⟨e'⟩ := nonempty_pushforward_pullback_iso_twistPow L (zeroScheme X L t)
    (-((n + 1 : ℕ) : ℤ))
  refine (layerCohomologyVanishes_iff (zeroScheme X L t) k f n i).trans ?_
  refine (cohomologyOverFieldIso k _ ((Scheme.Modules.pullback _).mapIso e) i).isZero_iff.trans ?_
  refine (cohomologyOverFieldPushforwardIsoOfIsClosedImmersion k _ f _ i).isZero_iff.trans ?_
  exact (cohomologyOverFieldIso k f e' i).isZero_iff

include f in
/-- `depth 𝒪_{X₀,x} + 1 = depth 𝒪_{X,x}` on `X₀ = V(t)`, for `t` regular (`𝒪_{X₀}` is read on `X` as
`ι_* 𝒪_{X₀}`). -/
theorem sheafDepthAt_quotientModule_add_one
    (ht : Mono (Stacks.EnriquesSeveriZariski.sectionHom L t)) {x : X}
    (hx : x ∈ (zeroScheme X L t).support) :
    sheafDepthAt (quotientModule (zeroScheme X L t)) x + 1 =
      Module.depth (X.presheaf.stalk x) (maximalIdeal (X.presheaf.stalk x))
        (X.presheaf.stalk x) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨e⟩ := nonempty_idealModulePow_zeroScheme_iso L t ht 1
  have := Stacks.Algebraization.isInvertibleModule_tensorPowScheme X L (-((1 : ℕ) : ℤ))
  exact sheafDepthAt_add_one_of_epi (unitMap (zeroScheme X L t ^ 1).subschemeι) (epi_unitMap _) _ e
    (unitStalkEquiv_kernelι_mem (zeroScheme X L t) hx)

include f in
/-- **XII.3.6, the depth of `X` along `X₀`** (SGA's "which implies by virtue of XII.1.4 that … `X`
is of depth `≥ 3` at the closed points of `X₀`"): let `X` be proper over a field `k`, `L` ample,
`t ∈ Γ(X, L)` regular, `X₀ = V(t)`, `depth 𝒪_{X,x} ≥ 2` at the closed points of `X`, and
`H¹(X₀, 𝒪_{X₀}(-n-1)) = 0` for all `n ≥ 0`. Then `depth 𝒪_{X,x} ≥ 3` at the closed points of
`X₀`. -/
theorem three_le_depth_of_layerCohomologyVanishes (hL : Stacks.Ample.IsAmple X L)
    (ht : Mono (Stacks.EnriquesSeveriZariski.sectionHom L t))
    (h2 : ∀ x : X, IsClosed ({x} : Set X) →
      2 ≤ Module.depth (X.presheaf.stalk x) (maximalIdeal (X.presheaf.stalk x))
        (X.presheaf.stalk x))
    (hvan : ∀ n : ℕ, LayerCohomologyVanishes (zeroScheme X L t) n 1) (x : X)
    (hx : x ∈ (zeroScheme X L t).support) (hcl : IsClosed ({x} : Set X)) :
    3 ≤ Module.depth (X.presheaf.stalk x) (maximalIdeal (X.presheaf.stalk x))
      (X.presheaf.stalk x) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  set G := quotientModule (zeroScheme X L t) with hG
  have : SheafOfModules.IsCoherent G :=
    ClosedImmersionCoherentImage.isCoherent_pushforward_unit
      (zeroScheme X L t ^ 1).subschemeι
  -- `G` has depth `≥ 1` at the closed points
  have hG1 (y : X) (hy : IsClosed ({y} : Set X)) : 1 ≤ sheafDepthAt G y := by
    by_cases hyY : y ∈ (zeroScheme X L t).support
    · have h := h2 y hy
      rw [← sheafDepthAt_quotientModule_add_one L t k f ht hyY] at h
      exact (ENat.add_le_add_iff_right (by norm_num)).mp (show (1 : ℕ∞) + 1 ≤ _ + 1 from h)
    · obtain ⟨w, hw⟩ := exists_isUnit_unitStalkEquiv_kernelι (zeroScheme X L t) hyY
      rw [sheafDepthAt_eq_top_of_epi (unitMap (zeroScheme X L t ^ 1).subschemeι) (epi_unitMap _)
        w hw]
      exact le_top
  obtain ⟨m₀, h0⟩ := exists_isZero_cohomologyOverField_zero_twist k f L hL G hG1
  have h1 := lt_sheafDepthAt_of_isZero_cohomologyOverField_twist L k f hL 1 G
    ⟨min m₀ (-1), fun m hm i hi ↦ by
      interval_cases i
      · exact h0 m (hm.trans (min_le_left _ _))
      · obtain ⟨n, hn⟩ : ∃ n : ℕ, m = -((n + 1 : ℕ) : ℤ) :=
          ⟨(-m - 1).toNat, by have := hm.trans (min_le_right _ _); omega⟩
        rw [hn]
        exact (layerCohomologyVanishes_zeroScheme_iff L t k f ht n 1).mp (hvan n)⟩ x hcl
  rw [← sheafDepthAt_quotientModule_add_one L t k f ht hx]
  exact add_le_add_left (Order.add_one_le_of_lt h1) 1

include f in
/-- **XII.3.6**, as SGA states it: let `X` be proper over a field `k`, `L` ample, `t ∈ Γ(X, L)`
regular, `X₀ = V(t)`, and suppose `depth 𝒪_{X,x} ≥ 2` at the closed points of `X`.
(i) If `H¹(X₀, 𝒪_{X₀}(-n-1)) = 0` for all `n ≥ 0`, `Pic(U) → Pic(X₀)` is injective for every open
`U ⊇ X₀`.
(ii) If moreover `H²(X₀, 𝒪_{X₀}(-n-1)) = 0` for all `n ≥ 0`, every class of `Pic(X₀)` comes from
some `Pic(U)` (with (i): `lim_U Pic(U) → Pic(X₀)` is bijective); and if the local rings of `X` at
the closed points off `X₀` are parafactorial, `Pic(X) → Pic(X₀)` is bijective.

Compared with SGA: `X` is proper (SGA: projective). The vanishing is written with
`LayerCohomologyVanishes`; `layerCohomologyVanishes_zeroScheme_iff` says that it is the vanishing of
the cohomology of `𝒪_{X₀}(-n-1)`. `X₀ = V(ℐ)` is written `V(ℐ¹)`. -/
theorem picardLefschetz_zeroScheme (hL : Stacks.Ample.IsAmple X L)
    (ht : Mono (Stacks.EnriquesSeveriZariski.sectionHom L t))
    (h2 : ∀ x : X, IsClosed ({x} : Set X) →
      2 ≤ Module.depth (X.presheaf.stalk x) (maximalIdeal (X.presheaf.stalk x))
        (X.presheaf.stalk x))
    (hvan1 : ∀ n : ℕ, LayerCohomologyVanishes (zeroScheme X L t) n 1) :
    (∀ (U : X.Opens) (hU : ((zeroScheme X L t).support : Set X) ⊆ U), Function.Injective
      (Stacks.Picard.schemePullbackClass (thickeningToOpen (zeroScheme X L t) 0 U hU))) ∧
    ((∀ n : ℕ, LayerCohomologyVanishes (zeroScheme X L t) n 2) →
      (∀ c : (zeroScheme X L t ^ (0 + 1)).subscheme.picardGroup, ∃ (U : X.Opens)
        (hU : ((zeroScheme X L t).support : Set X) ⊆ U) (c' : U.toScheme.picardGroup),
        Stacks.Picard.schemePullbackClass (thickeningToOpen (zeroScheme X L t) 0 U hU) c' = c) ∧
      ((∀ x : X, x ∉ (zeroScheme X L t).support → IsClosed ({x} : Set X) →
          IsParafactorial (X.presheaf.stalk x)) →
        Function.Bijective
          (Stacks.Picard.schemePullbackClass (zeroScheme X L t ^ (0 + 1)).subschemeι))) := by
  have h3 := three_le_depth_of_layerCohomologyVanishes L t k f hL ht h2 hvan1
  refine ⟨injective_schemePullbackClass_zeroScheme k f L hL t h2 hvan1, fun hvan2 ↦
    ⟨exists_schemePullbackClass_zeroScheme_eq k f L hL t h2 h3 fun n ↦ ⟨hvan1 n, hvan2 n⟩,
      fun hpara ↦ bijective_schemePullbackClass_zeroScheme k f L hL t h2 h3
        (fun n ↦ ⟨hvan1 n, hvan2 n⟩) hpara⟩⟩

end SGA.SGA2.ExposeXII
