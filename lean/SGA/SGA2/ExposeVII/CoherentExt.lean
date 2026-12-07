/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeVI.SupportedExtQuasicoherent
import SGA.SGA2.ExposeVI.SupportedExtSupport
import SGA.Foundations.Cohomology.LocalCohomologySheaf
import StacksFrontier.AlgebraicGeometry.Cohomology.Coherent.NoetherianCoherent
import StacksFrontier.AlgebraicGeometry.Modules.CoherentLocal

/-!
# SGA 2, VII.1.5–VII.1.6: coherence of `ℰxtⁱ_Y(F, G)`

On a locally noetherian scheme, for `F` and `G` coherent:

* `schemeExt_isCoherent`: the ordinary sheaves `ℰxtⁱ(F, G)` are coherent (quoted by SGA from EGA);
* `closedExt_isCoherent_of_support_subset` (VII.1.6): `ℰxtⁱ_Y(F, G)` is coherent if `Supp F ⊆ Y`;
* `isCoherent_iff_of_exact` (VII.1.5): the exact-sequence argument.

Coherent modules are `SheafOfModules.IsCoherent` here, which on a locally noetherian scheme is the
same as `IsFinitePresentation`, the form used in the other statements of Exposés VI and VII.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry
open SGA.SGA2.ExposeVI
open scoped ZeroObject

namespace SGA.SGA2.ExposeVII

set_option backward.isDefEq.respectTransparency false

section Closure

variable {X : Scheme.{u}} [IsLocallyNoetherian X]

/-- A module isomorphic to a coherent module is coherent. -/
theorem isCoherent_of_iso' {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N) (h : M.IsCoherent) :
    N.IsCoherent :=
  have := h
  Stacks.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso (R := X.ringCatSheaf) e.symm

/-- Coherent modules on a locally noetherian scheme are closed under kernels, cokernels and
extensions. -/
theorem closedUnderSequences_isCoherent :
    ClosedUnderSequences (D := X.Modules) (fun M => M.IsCoherent) where
  zero A hA := by
    have hO : SheafOfModules.IsCoherent (SheafOfModules.unit.{u} X.ringCatSheaf) :=
      Stacks.AlgebraicGeometry.CoherentOfFiniteType.isCoherent_unit
    let O : X.Modules := SheafOfModules.unit.{u} X.ringCatSheaf
    have hk := Stacks.AlgebraicGeometry.ProperMapping.isCoherent_kernel_modules
      (M := O) (N := O) hO hO (𝟙 O)
    exact isCoherent_of_iso' ((isZero_kernel_of_mono (𝟙 O)).iso hA) hk
  of_iso e h := isCoherent_of_iso' e h
  kernel f hA hB := Stacks.AlgebraicGeometry.ProperMapping.isCoherent_kernel_modules hA hB f
  cokernel f hA hB := Stacks.AlgebraicGeometry.ProperMapping.isCoherent_cokernel_modules hA hB f
  extension hS h₁ h₃ :=
    Stacks.AlgebraicGeometry.ProperMapping.isCoherent_X₂_of_shortExact_modules hS h₁ h₃

/-- On a locally noetherian scheme, coherent means of finite presentation. -/
theorem isCoherent_iff_isFinitePresentation (F : X.Modules) :
    F.IsCoherent ↔ F.IsFinitePresentation :=
  Stacks.AlgebraicGeometry.CoherentOfFiniteType.isCoherent_iff_isFinitePresentation F

end Closure

section Affine

variable {R : CommRingCat.{u}} [IsNoetherianRing R]

/-- The sheaf of a finite module over a noetherian ring is coherent. -/
theorem isCoherent_tilde_of_finite (M : ModuleCat.{u} R) [Module.Finite R M] :
    (tilde M).IsCoherent :=
  (Stacks.AlgebraicGeometry.ProperMapping.isCoherent_iff (tilde M)).mpr
    (Stacks.AlgebraicGeometry.CoherentTFAE.isCoherent_tilde M)

omit [IsNoetherianRing R] in
/-- The module of a coherent sheaf on an affine scheme is finite. -/
theorem finite_coefficients_of_isCoherent (G : (Spec R).Modules) [G.IsQuasicoherent]
    (hG : G.IsCoherent) : Module.Finite R ((moduleSpecΓFunctor (R := R)).obj G) := by
  have h : (tilde ((moduleSpecΓFunctor (R := R)).obj G)).IsCoherent :=
    isCoherent_of_iso' (asIso G.fromTildeΓ).symm hG
  exact (AlgebraicGeometry.tilde_isFiniteType_iff _).mp h.isFiniteType

/-- `ℰxtⁿ(M~, N~)` is coherent for finite modules `M`, `N` over a noetherian ring. -/
theorem schemeExt_tilde_isCoherent (N : ModuleCat.{u} R) [Module.Finite R N] (n : ℕ) :
    ∀ (M : ModuleCat.{u} R) [Module.Finite R M],
      ((schemeExt (tilde M) n).obj (tilde N)).IsCoherent := by
  have hP := closedUnderSequences_isCoherent (X := Spec R)
  induction n with
  | zero =>
    intro M _
    have : Module.FinitePresentation R M := Module.finitePresentation_of_finite _ _
    have h : (tilde (ModuleCat.of R (M →ₗ[R] N))).IsCoherent := isCoherent_tilde_of_finite _
    exact isCoherent_of_iso' (affineInternalHomIso M N ≪≫
      ((schemeHomFunctor (tilde M)).rightDerivedZeroIsoSelf.app (tilde N)).symm) h
  | succ n ih =>
    intro M _
    obtain ⟨k, S, hS, h2, h3, h1⟩ := exists_finiteFree_shortExact M
    subst h3
    have : Module.Finite R S.X₂ := h2 ▸ inferInstanceAs (Module.Finite R (Fin k → R))
    have hT := tilde_map_shortExact hS
    have hz : IsZero ((schemeExt (tilde S.X₂) (n + 1)).obj (tilde N)) := by
      have h := isZero_schemeExt_finiteFree_succ k n (tilde N)
      rw [← h2] at h
      exact h
    obtain ⟨w₃, e₃⟩ := rightDerived_exact₃ (schemeHomSequence (S.map (tilde.functor R)))
      (fun G _ => schemeHomSequence_shortExact _ hT G) (tilde N) n
    obtain ⟨w₁, e₁⟩ := rightDerived_exact₁ (schemeHomSequence (S.map (tilde.functor R)))
      (fun G _ => schemeHomSequence_shortExact _ hT G) (tilde N) n
    have e₂ := ShortComplex.exact_of_isZero_X₂
      (ShortComplex.mk (((schemeHomSequence (S.map (tilde.functor R))).f.rightDerived (n + 1)).app
        (tilde N)) (0 : _ ⟶ (0 : (Spec R).Modules)) comp_zero) hz
    exact hP.mid _ _ _ _ w₃ w₁ comp_zero e₃ e₁ e₂ (ih S.X₂) (ih S.X₁)
      (hP.zero _ hz) (hP.zero _ (isZero_zero _))

end Affine

section Global

variable {X : Scheme.{u}} [IsLocallyNoetherian X]

/-- Every section is supported in all of `X`. -/
theorem mem_gammaZSections_top {X : Scheme.{u}} (G : X.Modules) (U : X.Opens) (s : Γ(G, U)) :
    s ∈ ExposeI.gammaZSections ((SheafOfModules.toSheaf X.ringCatSheaf).obj G) ⊤ U := by
  change G.presheaf.map (homOfLE (inf_le_left : U ⊓ (⊤ : Closeds X).compl ≤ U)).op s = 0
  refine TopCat.Presheaf.section_ext ((SheafOfModules.toSheaf X.ringCatSheaf).obj G) _ _ 0
    fun x hx => ?_
  exact (hx.2 (Set.mem_univ x)).elim

/-- `Γ_X` is the identity functor. -/
def schemeGammaTopIso (X : Scheme.{u}) : schemeGammaZFunctor (⊤ : Closeds X) ≅ 𝟭 X.Modules where
  hom :=
    { app G := moduleGammaZSheafι X.ringCatSheaf ⊤ G
      naturality _ _ a := moduleGammaZSheafMap_comp_ι X.ringCatSheaf ⊤ a }
  inv :=
    { app G := ⟨PresheafOfModules.homMk
        { app U := AddCommGrpCat.ofHom
            { toFun s := ⟨s, mem_gammaZSections_top G U.unop s⟩
              map_zero' := rfl
              map_add' _ _ := rfl }
          naturality _ _ _ := rfl }
        (fun _ _ _ => rfl)⟩
      naturality _ _ _ := rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- `ℰxtⁿ(F, G)` with support in all of `X` is the ordinary `ℰxtⁿ(F, G)`. -/
def schemeClosedExtTopIso {X : Scheme.{u}} (F : X.Modules) (n : ℕ) :
    schemeClosedExt F ⊤ n ≅ schemeExt F n :=
  ExposeI.rightDerivedFunctorIso
    (Functor.isoWhiskerLeft (schemeHomFunctor F) (schemeGammaTopIso X) ≪≫
      Functor.rightUnitor (schemeHomFunctor F)) n

/-- Coherence of a module may be checked on affine charts. -/
theorem isCoherent_of_affineCharts (G : X.Modules)
    (h : ∀ U : X.affineOpens, (G.restrict U.2.fromSpec).IsCoherent) : G.IsCoherent := by
  obtain ⟨κ, hκ, hκcover⟩ := Opens.isBasis_iff_cover.mp X.isBasis_affineOpens (⊤ : X.Opens)
  refine AlgebraicGeometry.Modules.isCoherent_of_restrict G (fun i : κ => i.val) ?_ fun i => ?_
  · rw [← sSup_eq_iSup']
    exact hκcover.symm
  · let hU : IsAffineOpen i.val := hκ i.property
    have : IsLocallyNoetherian (Spec Γ(X, i.val)) :=
      isLocallyNoetherian_of_isOpenImmersion hU.fromSpec
    have h1 := Stacks.AlgebraicGeometry.ReflexiveModules.isCoherent_restrict_of_isOpenImmersion
      hU.isoSpec.hom (G.restrict hU.fromSpec) (h ⟨i.val, hU⟩)
    exact isCoherent_of_iso'
      ((Scheme.Modules.restrictFunctorComp hU.isoSpec.hom hU.fromSpec).symm.app G ≪≫
        (Scheme.Modules.restrictFunctorCongr hU.isoSpec_hom_fromSpec).app G) h1

/-- **The sheaves `ℰxtⁿ(F, G)` of coherent modules are coherent**, on a locally noetherian scheme
(with support in all of `X`). -/
theorem schemeClosedExt_top_isCoherent (F G : X.Modules) (hF : F.IsCoherent) (hG : G.IsCoherent)
    (n : ℕ) : ((schemeClosedExt F ⊤ n).obj G).IsCoherent := by
  refine isCoherent_of_affineCharts _ fun U => ?_
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian U
  have hF' := Stacks.AlgebraicGeometry.ReflexiveModules.isCoherent_restrict_of_isOpenImmersion
    U.2.fromSpec F hF
  have hG' := Stacks.AlgebraicGeometry.ReflexiveModules.isCoherent_restrict_of_isOpenImmersion
    U.2.fromSpec G hG
  have : (F.restrict U.2.fromSpec).IsQuasicoherent :=
    (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent _).1
  have : (G.restrict U.2.fromSpec).IsQuasicoherent :=
    (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent _).1
  have := finite_coefficients_of_isCoherent _ hF'
  have := finite_coefficients_of_isCoherent _ hG'
  have h := schemeExt_tilde_isCoherent ((moduleSpecΓFunctor (R := Γ(X, U))).obj
    (G.restrict U.2.fromSpec)) n ((moduleSpecΓFunctor (R := Γ(X, U))).obj (F.restrict U.2.fromSpec))
  let eF : tilde ((moduleSpecΓFunctor (R := Γ(X, U))).obj (F.restrict U.2.fromSpec)) ≅
      F.restrict U.2.fromSpec := asIso (F.restrict U.2.fromSpec).fromTildeΓ
  let eG : tilde ((moduleSpecΓFunctor (R := Γ(X, U))).obj (G.restrict U.2.fromSpec)) ≅
      G.restrict U.2.fromSpec := asIso (G.restrict U.2.fromSpec).fromTildeΓ
  have hT : schemeClosedSupportPreimage U.2.fromSpec (⊤ : Closeds X) = ⊤ := rfl
  exact isCoherent_of_iso' ((schemeExt _ n).mapIso eG ≪≫
    (schemeExtIsoOfIso eF n).app (G.restrict U.2.fromSpec) ≪≫
    ((schemeClosedExtTopIso (F.restrict U.2.fromSpec) n).app (G.restrict U.2.fromSpec)).symm ≪≫
    ((schemeClosedExtRestrictIso U.2.fromSpec F ⊤ n).app G).symm) h

/-- The ordinary sheaves `ℰxtⁿ(F, G)` of coherent modules are coherent. -/
theorem schemeExt_isCoherent (F G : X.Modules) (hF : F.IsCoherent) (hG : G.IsCoherent) (n : ℕ) :
    ((schemeExt F n).obj G).IsCoherent :=
  isCoherent_of_iso' ((schemeClosedExtTopIso F n).app G)
    (schemeClosedExt_top_isCoherent F G hF hG n)

/-- **SGA 2 VII.1.6**: if `F` and `G` are coherent and `Supp F ⊆ Y`, then `ℰxtⁿ_Y(F, G)` is coherent
(for `n` a natural number; `X` is locally noetherian, as in VII.1.5). -/
theorem closedExt_isCoherent_of_support_subset (F G : X.Modules) (hF : F.IsCoherent)
    (hG : G.IsCoherent) (Y : Closeds X) (hY : schemeModuleSupport F ⊆ Y) (n : ℕ) :
    ((schemeClosedExt F Y n).obj G).IsCoherent :=
  isCoherent_of_iso' ((schemeClosedExtIsoTop F hY n).app G).symm
    (schemeClosedExt_top_isCoherent F G hF hG n)

/-- The argument of **SGA 2 VII.1.5** for one exact sequence `A → B → C → D` of quasi-coherent
modules: if `A` and `D` are coherent, then `C` is coherent if and only if `B` is. In SGA the
sequence is `Tⁱ⁻¹F' → TⁱF'' → TⁱF → TⁱF'` for an exact contravariant `∂`-functor `T` with values in
all `𝒪`-modules; that `B = TⁱF''` and `C = TⁱF` are quasi-coherent is not assumed there, but the
kernels and images in the proof must be quasi-coherent for the argument to work. It holds for `T =
ℰxt_Y(-, G)` by VI.2.1. -/
theorem isCoherent_iff_of_exact {A B C D : X.Modules} (a : A ⟶ B) (b : B ⟶ C) (c : C ⟶ D)
    (hab : a ≫ b = 0) (hbc : b ≫ c = 0) (h₁ : (ShortComplex.mk a b hab).Exact)
    (h₂ : (ShortComplex.mk b c hbc).Exact) (hA : A.IsCoherent) (hD : D.IsCoherent)
    [hB : B.IsQuasicoherent] [hC : C.IsQuasicoherent] : C.IsCoherent ↔ B.IsCoherent := by
  have hP := closedUnderSequences_isCoherent (X := X)
  let Q : ObjectProperty X.Modules := SheafOfModules.isQuasicoherent X.ringCatSheaf
  have hQ : Q.IsWeakSerreClass :=
    Stacks.AlgebraicGeometry.QuasicoherentWeakSerre.isQuasicoherent_isWeakSerreClass X
  -- the cokernel of `b` is a quasi-coherent submodule of `D`
  have hcok : (cokernel b).IsCoherent := by
    have : (cokernel b).IsQuasicoherent := Q.prop_cokernel b hB hC
    have hm : Mono (cokernel.desc b c hbc) := h₂.mono_cokernelDesc
    exact Stacks.AlgebraicGeometry.CoherentOfFiniteType.isCoherent_of_mono_of_isQuasicoherent hD
      (cokernel.desc b c hbc)
  -- the kernel of `b` is a quasi-coherent quotient of `A`
  have hker : (kernel b).IsCoherent := by
    have hq : (kernel b).IsQuasicoherent := Q.prop_kernel b hB hC
    have he : Epi (kernel.lift b a hab) := h₁.epi_kernelLift
    exact Stacks.AlgebraicGeometry.CoherentOfFiniteType.isCoherent_of_epi_of_isQuasicoherent hA
      (kernel.lift b a hab)
  have e₀ : (ShortComplex.mk b (cokernel.π b) (cokernel.condition b)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel b)
  have e₁ : (ShortComplex.mk (kernel.ι b) b (kernel.condition b)).Exact :=
    ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel b)
  constructor
  · intro h
    exact hP.mid (0 : (0 : X.Modules) ⟶ kernel b) (kernel.ι b) b (cokernel.π b) zero_comp
      (kernel.condition b) (cokernel.condition b)
      ((ShortComplex.exact_iff_mono _ rfl).mpr (inferInstanceAs (Mono (kernel.ι b)))) e₁ e₀
      (hP.zero _ (isZero_zero _)) hker h hcok
  · intro h
    exact hP.mid a b (cokernel.π b) (0 : cokernel b ⟶ (0 : X.Modules)) hab (cokernel.condition b)
      comp_zero h₁ e₀ ((ShortComplex.exact_iff_epi _ rfl).mpr
        (inferInstanceAs (Epi (cokernel.π b)))) hA h hcok (hP.zero _ (isZero_zero _))

end Global

end SGA.SGA2.ExposeVII
