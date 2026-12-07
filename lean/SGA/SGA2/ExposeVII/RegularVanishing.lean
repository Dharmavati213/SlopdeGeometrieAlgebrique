/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeVII.SupportedExtLocalization
import SGA.SGA2.ExposeVII.CoherenceBelowDepth

/-!
# SGA 2, VII.2.1: `ℰxtⁱ_Y(F, G)` on a regular scheme, in high degrees

Let `X` be locally noetherian with regular local rings, `Y` closed and `F`, `G` coherent.

* `notMem_schemeModuleSupport_closedExt`: `ℰxtⁱ_Y(F, G)` is zero at `x` if `i > dim 𝒪_{X,x}`;
* `closedExt_isZero_of_regular` (VII.2.1 (1)): `ℰxtⁱ_Y(F, G) = 0` if `i > dim 𝒪_{X,x}` for every
  `x ∈ Y ∩ Supp F`;
* `closedExt_isCoherent_of_regular` (VII.2.1 (2)): `ℰxtⁱ_Y(F, G)` is coherent if `i > dim 𝒪_{X,x}`
  for every `x ∈ Y ∩ closure (Supp F - Y)`. -/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry
open SGA.SGA2.ExposeVI

namespace SGA.SGA2.ExposeVII

set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{u}} [IsLocallyNoetherian X]

omit [IsLocallyNoetherian X] in
/-- The support of a module of finite presentation is closed. -/
theorem isClosed_schemeModuleSupport (F : X.Modules) [F.IsFinitePresentation] :
    IsClosed (schemeModuleSupport F) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨U, hU, hxU, _, hfin⟩ :=
    ExposeIII.exists_affine_mem_subset_finiteCoefficients F (V := ⊤) (x := x) (by simp)
  have := hfin
  have hs : IsClosed (schemeModuleSupport (F.restrict hU.fromSpec)) := by
    rw [← affineModuleCoefficients_support, Module.support_eq_zeroLocus]
    exact PrimeSpectrum.isClosed_zeroLocus _
  rw [schemeModuleSupport_restrict] at hs
  obtain ⟨p, rfl⟩ : x ∈ Set.range hU.fromSpec := hU.range_fromSpec.symm ▸ hxU
  refine Filter.mem_of_superset (hU.fromSpec.isOpenEmbedding.isOpenMap.image_mem_nhds
    (hs.isOpen_compl.mem_nhds hx)) ?_
  rintro _ ⟨q, hq, rfl⟩
  exact hq

omit [IsLocallyNoetherian X] in
/-- `ℰxtⁱ_Y(F, G)` is zero at the points outside `Supp F`. -/
theorem schemeModuleSupport_closedExt_subset (Y : Closeds X) (F G : X.Modules)
    [F.IsFinitePresentation] (i : ℕ) :
    schemeModuleSupport ((schemeClosedExt F Y i).obj G) ⊆ schemeModuleSupport F := by
  intro x hx
  by_contra hxF
  let U : X.Opens := ⟨(schemeModuleSupport F)ᶜ, (isClosed_schemeModuleSupport F).isOpen_compl⟩
  have hFU : IsZero (F.restrict U.ι) := by
    refine schemeModule_isZero_of_stalk_subsingleton _ fun y => ?_
    refine not_nontrivial_iff_subsingleton.mp fun hy => ?_
    have hy' : y ∈ schemeModuleSupport (F.restrict U.ι) := hy
    rw [schemeModuleSupport_restrict] at hy'
    exact y.2 hy'
  have hz : IsZero ((schemeClosedExt (F.restrict U.ι) (schemeClosedSupportPreimage U.ι Y) i).obj
      (G.restrict U.ι)) := by
    refine isZero_rightDerived_of_isZero _ (fun A => ?_) i _
    refine (schemeGammaZFunctor _).map_isZero ?_
    exact (isZero_schemeExt_of_isZero hFU 0 A).of_iso
      ((schemeHomFunctor (F.restrict U.ι)).rightDerivedZeroIsoSelf.app A).symm
  exact notMem_schemeModuleSupport_of_isZero_restrict _ U
    (hz.of_iso ((schemeClosedExtRestrictIso U.ι F Y i).app G)) (x := x) hxF hx

omit [IsLocallyNoetherian X] in
/-- `ℰxtⁱ_Y(F, G)` is zero at the points outside `Y`. -/
theorem schemeModuleSupport_closedExt_subset_closed (Y : Closeds X) (F G : X.Modules) (i : ℕ) :
    schemeModuleSupport ((schemeClosedExt F Y i).obj G) ⊆ Y := by
  intro x hx
  by_contra hxY
  let U : X.Opens := Y.compl
  have hz : IsZero ((schemeClosedExt (F.restrict U.ι) (schemeClosedSupportPreimage U.ι Y) i).obj
      (G.restrict U.ι)) := by
    have he : ((schemeClosedSupportPreimage U.ι Y : Closeds U.toScheme) : Set U.toScheme) = ∅ := by
      ext y
      exact ⟨fun hy => y.2 hy, fun hy => hy.elim⟩
    exact isZero_rightDerived_of_isZero
      (schemeClosedHomFunctor (F.restrict U.ι) (schemeClosedSupportPreimage U.ι Y))
      (fun A => isZero_schemeGammaZ_of_isEmpty (schemeClosedSupportPreimage U.ι Y) he
        ((schemeHomFunctor (F.restrict U.ι)).obj A)) i (G.restrict U.ι)
  exact notMem_schemeModuleSupport_of_isZero_restrict _ U
    (hz.of_iso ((schemeClosedExtRestrictIso U.ι F Y i).app G)) (x := x) hxY hx

/-- If `𝒪_{X,x}` is regular of dimension `< i`, then `ℰxtⁱ_Y(F, G)` is zero at `x`, for `F` coherent
and `G` quasi-coherent. -/
theorem notMem_schemeModuleSupport_closedExt (Y : Closeds X) (F G : X.Modules)
    [F.IsFinitePresentation] [G.IsQuasicoherent] (x : X)
    (hx : IsRegularLocalRing (X.presheaf.stalk x)) (i : ℕ)
    (hi : ringKrullDim (X.presheaf.stalk x) < i) :
    x ∉ schemeModuleSupport ((schemeClosedExt F Y i).obj G) := by
  obtain ⟨U, hU, hxU, _, hfin⟩ :=
    ExposeIII.exists_affine_mem_subset_finiteCoefficients F (V := ⊤) (x := x) (by simp)
  have := hfin
  have hN : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let R := Γ(X, U)
  let p : PrimeSpectrum R := hU.primeIdealOf ⟨x, hxU⟩
  have hpx : hU.fromSpec p = x := hU.fromSpec_primeIdealOf ⟨x, hxU⟩
  -- the local ring of `R` at `p` is the local ring of `X` at `x`
  let : Algebra R (X.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, hxU⟩ : U)
  have hloc : IsLocalization.AtPrime (X.presheaf.stalk x) p.asIdeal :=
    hU.isLocalization_stalk ⟨x, hxU⟩
  let e : X.presheaf.stalk x ≃+* Localization.AtPrime p.asIdeal :=
    (IsLocalization.algEquiv p.asIdeal.primeCompl (X.presheaf.stalk x)
      (Localization.AtPrime p.asIdeal)).toRingEquiv
  have hreg : IsRegularLocalRing (Localization.AtPrime p.asIdeal) :=
    IsRegularLocalRing.of_ringEquiv e
  obtain ⟨d, hd⟩ : ∃ d : ℕ, ringKrullDim (Localization.AtPrime p.asIdeal) = d :=
    ⟨_, IsRegularLocalRing.spanFinrank_maximalIdeal.symm⟩
  have hdi : d < i := by
    rw [ringKrullDim_eq_of_ringEquiv e, hd] at hi
    exact_mod_cast hi
  -- pass to the affine chart
  obtain ⟨I, hI⟩ := exists_affineSupportClosed_eq R (schemeClosedSupportPreimage hU.fromSpec Y)
  let M := (moduleSpecΓFunctor (R := R)).obj (F.restrict hU.fromSpec)
  let N := (moduleSpecΓFunctor (R := R)).obj (G.restrict hU.fromSpec)
  have : Module.Finite R M := hfin
  let eF : tilde M ≅ F.restrict hU.fromSpec := asIso (F.restrict hU.fromSpec).fromTildeΓ
  let eG : tilde N ≅ G.restrict hU.fromSpec := asIso (G.restrict hU.fromSpec).fromTildeΓ
  let e₁ : ((schemeClosedExt F Y i).obj G).restrict hU.fromSpec ≅
      (schemeClosedExt (tilde M) (schemeClosedSupportPreimage hU.fromSpec Y) i).obj (tilde N) :=
    (schemeClosedExtRestrictIso hU.fromSpec F Y i).app G ≪≫
      ((schemeClosedExtIsoOfIso eF _ i).app (G.restrict hU.fromSpec)).symm ≪≫
      ((schemeClosedExt (tilde M) _ i).mapIso eG).symm
  rw [← hI] at e₁
  have hsupp : p ∉ schemeModuleSupport (((schemeClosedExt F Y i).obj G).restrict hU.fromSpec) := by
    rw [schemeModuleSupport_eq_of_iso (e₁ ≪≫ schemeClosedExtTildeIso I M i N),
      schemeModuleSupport_tilde, Module.notMem_support_iff']
    exact fun m => exists_smul_eq_zero_rightDerived_of_regular I p hreg d hd M N i hdi m
  rw [schemeModuleSupport_restrict] at hsupp
  intro hxs
  exact hsupp (show hU.fromSpec p ∈ _ from hpx.symm ▸ hxs)

/-- **SGA 2 VII.2.1 (1)**: let `X` be locally noetherian with regular local rings, `F` coherent and
`G` quasi-coherent (SGA: coherent). If `i > dim 𝒪_{X,x}` for every `x ∈ Y ∩ Supp F`, that is `i > m`
in SGA's notation, then `ℰxtⁱ_Y(F, G) = 0`. -/
theorem closedExt_isZero_of_regular (hX : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x))
    (Y : Closeds X) (F G : X.Modules) [F.IsFinitePresentation] [G.IsQuasicoherent] (i : ℕ)
    (hi : ∀ x ∈ (Y : Set X) ∩ schemeModuleSupport F, ringKrullDim (X.presheaf.stalk x) < i) :
    IsZero ((schemeClosedExt F Y i).obj G) := by
  refine schemeModule_isZero_of_stalk_subsingleton _ fun x => ?_
  refine not_nontrivial_iff_subsingleton.mp fun hx => ?_
  have hx' : x ∈ schemeModuleSupport ((schemeClosedExt F Y i).obj G) := hx
  exact notMem_schemeModuleSupport_closedExt Y F G x (hX x) i
    (hi x ⟨schemeModuleSupport_closedExt_subset_closed Y F G i hx',
      schemeModuleSupport_closedExt_subset Y F G i hx'⟩) hx'

/-- **SGA 2 VII.2.1 (2)**: let `X` be locally noetherian with regular local rings, `F` and `G`
coherent, and `S' = closure (Supp F - Y)`. If `i > dim 𝒪_{X,x}` for every `x ∈ Y ∩ S'`, that is `i >
n` in SGA's notation, then `ℰxtⁱ_Y(F, G)` is coherent. -/
theorem closedExt_isCoherent_of_regular (hX : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x))
    (Y : Closeds X) (F G : X.Modules) (hF : F.IsCoherent) (hG : G.IsCoherent) (i : ℕ)
    (hi : ∀ x ∈ (Y : Set X) ∩ closure (schemeModuleSupport F ∩ (Y : Set X)ᶜ),
      ringKrullDim (X.presheaf.stalk x) < i) :
    ((schemeClosedExt F Y i).obj G).IsCoherent := by
  have : (quotientGammaZ Y F).IsFinitePresentation :=
    (isCoherent_iff_isFinitePresentation _).mp (quotientGammaZ_isCoherent Y F hF)
  have : G.IsQuasicoherent :=
    (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent G).1
  exact closedExt_isCoherent_of_isZero_quotient Y F G hF hG i
    (closedExt_isZero_of_regular hX Y (quotientGammaZ Y F) G i fun x hx =>
      hi x ⟨hx.1, schemeModuleSupport_quotientGammaZ_subset Y F hx.2⟩)

end SGA.SGA2.ExposeVII
