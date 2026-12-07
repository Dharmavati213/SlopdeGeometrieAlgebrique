/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.AlgebraicGeometry.Algebraization.LefschetzCone.ConeProIso
import StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionCriteria.FirstTermRealization
import StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionCriteria.PrincipalShortExactStalk

/-!
# The formal module on the cone: multiplication by `t`

Let `F̂ = (F_n)` be a coherent module on the formal completion of `X` along `X₀ = V(t)`, where `t` is a section of an
ample module `L`. It gives a system of modules on the cone of `X` without its vertex. Suppose that `t` is `F̂`-regular:
an element of `F_{n+1}` killed by a local equation of `X₀` is zero in `F_n` (`IsRegularAlong`). Then the sequences
`0 → F_n → F_{n+1} → F_0 → 0` on the cone, where the first map is multiplication by `t`, are exact
(`hasPrincipalShortExactSequences_coneSystem`).
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.GradedSections (powSections mul sectionRing)
open Stacks.AmpleFiniteAvoidance (nvOpen grading)
open Stacks.SectionRingProjMorphism (projHomOfIsAmple)
open Stacks.ModuleSkyscraper (modulesStalkFunctor modulesStalkFunctor_map_germ)
open Stacks.AlgebraicGeometry.ProjSheafFunctoriality
open Stacks.LefschetzCone Stacks.Algebraization

namespace SGA.SGA2.ExposeXII

section Regular

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- The condition "`t` is `F̂`-regular" for a system `F̂ = (F_n)` on the completion of `X` along `V(I)`: at every point of
`V(I)`, an element of `F_{n+1}` killed by a generator `a` of the ideal is zero in `F_n`. -/
def IsRegularAlong (F : ℕᵒᵖ ⥤ X.Modules) : Prop :=
  ∀ x ∈ I.support, ∃ a : X.presheaf.stalk x, IdealSheafData.stalk I x = Ideal.span {a} ∧
    ∀ (n : ℕ) (y : (modulesStalkFunctor X x).obj (F.obj (op (n + 1)))), a • y = 0 →
      ((modulesStalkFunctor X x).map (C := X.Modules) (F.map (homOfLE (Nat.le_succ n)).op)).hom y = 0

variable {I} {F : ℕᵒᵖ ⥤ X.Modules}

/-- The same condition for sections over an affine open set, where the ideal has one generator. -/
theorem IsRegularAlong.map_eq_zero (hF : IsRegularAlong I F) (n : ℕ) (U : X.affineOpens) (b : Γ(X, U.1))
    (hb : I.ideal U = Ideal.span {b}) (σ : Γ(F.obj (op (n + 1)), U.1)) (hσ : b • σ = 0) :
    (F.map (homOfLE (Nat.le_succ n)).op).app U.1 σ = 0 := by
  refine TopCat.Presheaf.section_ext ⟨(F.obj (op n)).presheaf, (F.obj (op n)).isSheaf⟩ U.1 _ _ fun x hx ↦ ?_
  have hstalk : IdealSheafData.stalk I x = Ideal.span {(X.presheaf.germ U.1 x hx).hom b} :=
    IdealSheafData.stalk_eq_span_germ_of_ideal_eq_span hx hb
  let y : (modulesStalkFunctor X x).obj (F.obj (op (n + 1))) := (F.obj (op (n + 1))).presheaf.germ U.1 x hx σ
  have hy : (X.presheaf.germ U.1 x hx).hom b • y = 0 := by
    have h := congrArg ((F.obj (op (n + 1))).presheaf.germ U.1 x hx) hσ
    rw [map_zero] at h
    refine Eq.trans ?_ h
    exact (AlgebraicGeometry.Scheme.Modules.germ_smul ..).symm
  have key : ((modulesStalkFunctor X x).map (C := X.Modules) (F.map (homOfLE (Nat.le_succ n)).op)).hom y = 0 := by
    by_cases hxI : x ∈ I.support
    · obtain ⟨a, ha, hreg⟩ := hF x hxI
      refine hreg n y ?_
      have hmem : a ∈ Ideal.span {(X.presheaf.germ U.1 x hx).hom b} := by
        rw [← hstalk, ha]
        exact Ideal.mem_span_singleton_self a
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hmem
      rw [mul_smul, hy, smul_zero]
    · have h1 : IdealSheafData.stalk I x = ⊤ := (IdealSheafData.stalk_eq_top_iff_notMem_support I x).2 hxI
      rw [hstalk, Ideal.span_singleton_eq_top] at h1
      have hy0 : y = 0 := by
        obtain ⟨c, hc⟩ := h1.exists_left_inv
        rw [← one_smul (X.presheaf.stalk x) y, ← hc, mul_smul, hy, smul_zero]
      rw [hy0, map_zero]
  refine Eq.trans ?_ (key.trans (map_zero ((F.obj (op n)).presheaf.germ U.1 x hx).hom).symm)
  exact (modulesStalkFunctor_map_germ x (F.map (homOfLE (Nat.le_succ n)).op) U.1 hx σ).symm

/-- The condition does not change if one replaces the system by an isomorphic one. -/
theorem IsRegularAlong.of_iso {F' : ℕᵒᵖ ⥤ X.Modules} (e : F' ≅ F) (hF : IsRegularAlong I F) :
    IsRegularAlong I F' := by
  intro x hx
  obtain ⟨a, ha, hreg⟩ := hF x hx
  refine ⟨a, ha, fun n y hy ↦ ?_⟩
  let Φ := modulesStalkFunctor X x
  have h1 : (Φ.map (C := X.Modules) (F.map (homOfLE (Nat.le_succ n)).op)).hom
      ((Φ.map (C := X.Modules) (e.hom.app (op (n + 1)))).hom y) = 0 :=
    hreg n _ (by rw [← map_smul, hy, map_zero])
  have hnat : Φ.map (C := X.Modules) (F'.map (homOfLE (Nat.le_succ n)).op) ≫
        Φ.map (C := X.Modules) (e.hom.app (op n)) =
      Φ.map (C := X.Modules) (e.hom.app (op (n + 1))) ≫
        Φ.map (C := X.Modules) (F.map (homOfLE (Nat.le_succ n)).op) := by
    rw [← Functor.map_comp, ← Functor.map_comp, e.hom.naturality]
  have h2 := (congrArg (fun χ ↦ χ.hom y) hnat).trans h1
  refine (ModuleCat.mono_iff_injective (Φ.map (C := X.Modules) (e.hom.app (op n)))).1 inferInstance ?_
  exact h2.trans (map_zero _).symm

end Regular

section Algebra

open Stacks.DegreeOneUnitAway HomogeneousLocalization

variable {A : Type u} [CommRing A] {σ : Type u} [SetLike σ A] [AddSubgroupClass σ A] {𝒜 : ℕ → σ} [GradedRing 𝒜]
  {M N : Type u} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] {τ τ' : Type*} [SetLike τ M]
  [AddSubgroupClass τ M] {𝓜 : ℤ → τ} [DirectSum.Decomposition 𝓜] [SetLike.GradedSMul 𝒜 𝓜] [SetLike τ' N]
  [AddSubgroupClass τ' N] {𝓝 : ℤ → τ'} [DirectSum.Decomposition 𝓝] {c b g : A} {m : ℕ}

omit [DirectSum.Decomposition 𝓝] [AddSubgroupClass τ' N] in
/-- Suppose that the elements of degree `0` of `M[1/g]` killed by the ratio `w` of `f` are killed by `φ`. Then `φ`
sends the elements of `M` killed by `f` to elements killed by a power of `g`. -/
theorem exists_pow_smul_map_eq_zero (hc : c ∈ 𝒜 (m + 1)) (hb : b ∈ 𝒜 m) (hcb : c * b = g) {f : A} (hf : f ∈ 𝒜 1)
    (φ : M →ₗ[A] N)
    (hker : ∀ z ∈ GradedModuleDegreeZeroLocalization 𝒜 𝓜 g, (chartRatio hc hb hcb hf).val • z = 0 →
      LocalizedModule.map (Submonoid.powers g) φ z = 0)
    {x : M} (hx : f • x = 0) : ∃ p : ℕ, g ^ p • φ x = 0 := by
  classical
  -- each component of `x` is killed by `f`
  have hfe : ∀ e : ℤ, f • (DirectSum.decompose 𝓜 x e : M) = 0 := by
    intro e
    by_cases he : e ∈ (DirectSum.decompose 𝓜 x).support
    · have hsum : ∑ e ∈ (DirectSum.decompose 𝓜 x).support, f • (DirectSum.decompose 𝓜 x e : M) = 0 := by
        rw [← Finset.smul_sum, DirectSum.sum_support_decompose, hx]
      refine Stacks.GradedLocalization.eq_zero_of_sum_eq_zero_of_homogeneous 𝓜 _ (fun e ↦ (1 : ℤ) + e)
        (fun _ _ _ _ h ↦ by simpa using h) (fun e ↦ f • (DirectSum.decompose 𝓜 x e : M)) (fun e _ ↦ ?_) hsum he
      exact SetLike.GradedSMul.smul_mem (A := 𝒜) (B := 𝓜) hf (DirectSum.decompose 𝓜 x e).2
    · rw [DFinsupp.notMem_support_iff.1 he]
      exact smul_zero f
  have key : ∀ e : ℤ, LocalizedModule.mk (φ (DirectSum.decompose 𝓜 x e : M)) (1 : Submonoid.powers g) = 0 := by
    intro e
    obtain ⟨z, hz, heq⟩ := exists_mk_eq_chartUnit_zpow_smul (𝓜 := 𝓜) hc hb hcb (DirectSum.decompose 𝓜 x e).2 0
    rw [show genPow g 0 = 1 from Subtype.ext (pow_zero g)] at heq
    set j : ℤ := e - (0 : ℕ) * (2 * m + 1)
    have h0 : (algebraMap A (Localization.Away g) f) •
        LocalizedModule.mk (DirectSum.decompose 𝓜 x e : M) (1 : Submonoid.powers g) = 0 := by
      rw [algebraMap_smul, LocalizedModule.smul'_mk, hfe e, LocalizedModule.zero_mk]
    rw [heq, algebraMap_eq_chartRatio_mul hc hb hcb hf, smul_smul, mul_assoc, ← Units.val_mul, mul_comm,
      mul_smul] at h0
    have hw : (chartRatio hc hb hcb hf).val • z = 0 := by
      exact (IsUnit.smul_eq_zero (chartUnit hcb * chartUnit hcb ^ j).isUnit).1 h0
    have h2 := hker z hz hw
    have h3 : LocalizedModule.mk (φ (DirectSum.decompose 𝓜 x e : M)) (1 : Submonoid.powers g) =
        LocalizedModule.map (Submonoid.powers g) φ
          (LocalizedModule.mk (DirectSum.decompose 𝓜 x e : M) (1 : Submonoid.powers g)) :=
      (LocalizedModule.map_mk _ _ _ _).symm
    rw [h3, heq, LinearMap.map_smul, h2, smul_zero]
  have hsum : LocalizedModule.mk (φ x) (1 : Submonoid.powers g) = 0 := by
    rw [← DirectSum.sum_support_decompose 𝓜 x, map_sum, mk_sum_one]
    exact Finset.sum_eq_zero fun e _ ↦ key e
  exact LocalizedModule.exists_pow_smul_eq_zero_of_mk_eq_zero (n := 0) (f := g)
    (by rw [show (⟨g ^ 0, ⟨0, rfl⟩⟩ : Submonoid.powers g) = 1 from Subtype.ext (pow_zero g)]; exact hsum)

end Algebra

section Tilde

/-- Let `φ : M → N` and `ψ : M → M` be maps of modules such that `φ` sends the kernel of `ψ` to elements that vanish
at the points of an open set `U` of `Spec R`. Then, on the stalks over `U`, `φ` kills the kernel of `ψ`. -/
theorem stalk_map_tilde_eq_zero {R : CommRingCat.{u}} {M N : ModuleCat.{u} R} (φ : M ⟶ N) (ψ : M ⟶ M)
    (U : (Spec R).Opens)
    (h : ∀ x : M, ψ.hom x = 0 → ∀ y : U.toScheme, ∃ g : R, g ∉ (U.ι.base y).asIdeal ∧ g • φ.hom x = 0)
    (y : U.toScheme)
    (b : (Scheme.Modules.toPresheaf _ ⋙ TopCat.Presheaf.stalkFunctor Ab.{u} y).obj
      ((Scheme.Modules.restrictFunctor U.ι).obj (tilde M)))
    (hb : (Scheme.Modules.toPresheaf _ ⋙ TopCat.Presheaf.stalkFunctor Ab.{u} y).map
      ((Scheme.Modules.restrictFunctor U.ι).map (tilde.map ψ)) b = 0) :
    (Scheme.Modules.toPresheaf _ ⋙ TopCat.Presheaf.stalkFunctor Ab.{u} y).map
      ((Scheme.Modules.restrictFunctor U.ι).map (tilde.map φ)) b = 0 := by
  set x : PrimeSpectrum.Top R := U.ι.base y with hx
  let E := Scheme.Modules.restrictStalkNatIso U.ι y
  have hE : ∀ {P Q : ModuleCat.{u} R} (χ : P ⟶ Q)
      (c : (Scheme.Modules.toPresheaf _ ⋙ TopCat.Presheaf.stalkFunctor Ab.{u} y).obj
        ((Scheme.Modules.restrictFunctor U.ι).obj (tilde P))),
      E.hom.app (tilde Q) ((Scheme.Modules.toPresheaf _ ⋙ TopCat.Presheaf.stalkFunctor Ab.{u} y).map
        ((Scheme.Modules.restrictFunctor U.ι).map (tilde.map χ)) c) =
      (Scheme.Modules.toPresheaf (Spec R) ⋙ TopCat.Presheaf.stalkFunctor Ab.{u} x).map (tilde.map χ)
        (E.hom.app (tilde P) c) := fun {P Q} χ c ↦
    ConcreteCategory.congr_hom (E.hom.naturality (tilde.map χ)) c
  have hinj : ∀ P : ModuleCat.{u} R, Function.Injective (E.hom.app (tilde P)) := fun P ↦
    (ConcreteCategory.bijective_of_isIso (E.hom.app (tilde P))).1
  apply hinj
  rw [hE, map_zero]
  have hb' := congrArg (E.hom.app (tilde M)) hb
  rw [hE, map_zero] at hb'
  generalize E.hom.app (tilde M) b = b' at hb'
  have hb1 : IsLocalizedModule.map x.asIdeal.primeCompl (tilde.toStalk M x).hom (tilde.toStalk M x).hom ψ.hom b' = 0 :=
    (tilde.toStalk_map ψ x b').symm.trans hb'
  refine (tilde.toStalk_map φ x b').trans ?_
  change IsLocalizedModule.map x.asIdeal.primeCompl (tilde.toStalk M x).hom (tilde.toStalk N x).hom φ.hom b' = 0
  obtain ⟨⟨m, s⟩, hm⟩ := IsLocalizedModule.mk'_surjective x.asIdeal.primeCompl (tilde.toStalk M x).hom b'
  rw [← hm] at hb1 ⊢
  simp only [Function.uncurry_apply_pair] at hb1 ⊢
  rw [IsLocalizedModule.map_mk'] at hb1 ⊢
  clear hm
  obtain ⟨t, ht⟩ := (IsLocalizedModule.mk'_eq_zero' _ _).1 hb1
  obtain ⟨g, hg, hgz⟩ := h ((t : R) • m) (by rw [map_smul]; exact ht) y
  refine (IsLocalizedModule.mk'_eq_zero' _ _).2 ⟨⟨g * t, x.asIdeal.primeCompl.mul_mem hg t.2⟩, ?_⟩
  rw [map_smul, smul_smul] at hgz
  exact hgz

end Tilde

section Situation

open Stacks.Cohomology.InverseSystems.TorsionFreeDivisible (proj)

attribute [local instance] mulCommutativeRingCatSheaf

variable (S : AlgebraizationSituation.{u}) (F : Stacks.Coherent.CoherentAdicSystems (idealOnOpen S))

/-- The sequence `0 → F_n → F_{n+1} → F_0 → 0` is exact if, on stalks, the transition map kills what `f` kills. -/
theorem shortExact_principalShortComplex_of_stalk {f : S.A} (hf : f ∈ S.I) (hI : S.I = Ideal.span {f}) (n : ℕ)
    (h : ∀ (y : S.U.toScheme) (b : (modulesStalkFunctor S.U.toScheme y).obj (systemObj S F (n + 1))),
      ((modulesStalkFunctor S.U.toScheme y).map ((mulBySection S f).app (systemObj S F (n + 1)))).hom b = 0 →
        ((modulesStalkFunctor S.U.toScheme y).map (systemMapSucc S F n)).hom b = 0) :
    (principalShortComplex S F hf n).ShortExact := by
  refine (AlgebraicGeometry.SheafOfModules.shortExact_iff_stalkFunctor_map_shortExact
    (O := S.U.toScheme.ringCatSheaf) _).2 fun y ↦ ?_
  have hinj : Function.Injective ((modulesStalkFunctor S.U.toScheme y).map (C := S.U.toScheme.Modules)
      (principalRaise S F hf n)).hom := by
    have hsurj : Function.Surjective ((modulesStalkFunctor S.U.toScheme y).map (C := S.U.toScheme.Modules)
        (systemMapSucc S F n)).hom := surjective_stalk_coherentAdicTransition F y n
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    obtain ⟨b, rfl⟩ := hsurj a
    refine h y b ?_
    have hcomp : (modulesStalkFunctor S.U.toScheme y).map (C := S.U.toScheme.Modules)
        ((mulBySection S f).app (systemObj S F (n + 1))) =
        (modulesStalkFunctor S.U.toScheme y).map (C := S.U.toScheme.Modules) (systemMapSucc S F n) ≫
          (modulesStalkFunctor S.U.toScheme y).map (C := S.U.toScheme.Modules) (principalRaise S F hf n) :=
      (congrArg (fun χ ↦ (modulesStalkFunctor S.U.toScheme y).map (C := S.U.toScheme.Modules) χ)
        (map_comp_principalRaise S F hf n).symm).trans (Functor.map_comp _ _ _)
    exact (congrArg (fun χ ↦ χ.hom b) hcomp).trans ha
  have hexact := Stacks.Coherent.IsCoherentAdicSystem.ker_stalk_proj_le_range_stalk_principalRaise F.property
    (scalarMap S f) (restrictTop_scalarMap_mem_idealOnOpen S hf) n y (stalk_idealOnOpen_eq_span_germOfBase S hI y)
  have hepi : Epi (proj (systemObj S F) (systemMapSucc S F) (n + 1)) := by
    have h1 : proj (systemObj S F) (systemMapSucc S F) (n + 1) = F.obj.map (homOfLE (Nat.zero_le (n + 1))).op :=
      Stacks.Coherent.IsCoherentAdicSystem.proj_eq_map F.obj (n + 1)
    rw [h1]
    exact F.property.epi_map (Nat.zero_le (n + 1))
  refine ShortComplex.ShortExact.mk' ?_ ((ModuleCat.mono_iff_injective _).2 hinj)
    (Functor.map_epi (AlgebraicGeometry.SheafOfModules.stalkFunctor S.U.toScheme.ringCatSheaf y)
      (proj (systemObj S F) (systemMapSucc S F) (n + 1)))
  exact (ShortComplex.moduleCat_exact_iff_ker_sub_range _).2 hexact

/-- The condition of `shortExact_principalShortComplex_of_stalk` does not change if one replaces the system by an
isomorphic one. -/
theorem stalk_map_eq_zero_of_iso {X : Scheme.{u}} {K G : ℕᵒᵖ ⥤ X.Modules} (e : K ≅ G)
    (μ : End (𝟭 (SheafOfModules.{u} X.ringCatSheaf))) (n : ℕ) (y : X)
    (h : ∀ b : (modulesStalkFunctor X y).obj (G.obj (op (n + 1))),
      ((modulesStalkFunctor X y).map (C := X.Modules) (μ.app (G.obj (op (n + 1))))).hom b = 0 →
        ((modulesStalkFunctor X y).map (C := X.Modules) (G.map (homOfLE (Nat.le_succ n)).op)).hom b = 0)
    (b : (modulesStalkFunctor X y).obj (K.obj (op (n + 1))))
    (hb : ((modulesStalkFunctor X y).map (C := X.Modules) (μ.app (K.obj (op (n + 1))))).hom b = 0) :
    ((modulesStalkFunctor X y).map (C := X.Modules) (K.map (homOfLE (Nat.le_succ n)).op)).hom b = 0 := by
  let Φ := modulesStalkFunctor X y
  have h1 : (Φ.map (C := X.Modules) (μ.app (G.obj (op (n + 1))))).hom
      ((Φ.map (C := X.Modules) (e.hom.app (op (n + 1)))).hom b) = 0 := by
    have hnat : Φ.map (C := X.Modules) (μ.app (K.obj (op (n + 1)))) ≫ Φ.map (C := X.Modules) (e.hom.app (op (n + 1))) =
        Φ.map (C := X.Modules) (e.hom.app (op (n + 1))) ≫ Φ.map (C := X.Modules) (μ.app (G.obj (op (n + 1)))) :=
      (Functor.map_comp _ _ _).symm.trans ((congrArg (fun χ ↦ Φ.map (C := X.Modules) χ)
        (μ.naturality (e.hom.app (op (n + 1)))).symm).trans (Functor.map_comp _ _ _))
    refine (congrArg (fun χ ↦ χ.hom b) hnat).symm.trans ?_
    exact (congrArg (Φ.map (C := X.Modules) (e.hom.app (op (n + 1)))).hom hb).trans (map_zero _)
  have hnat : Φ.map (C := X.Modules) (K.map (homOfLE (Nat.le_succ n)).op) ≫ Φ.map (C := X.Modules) (e.hom.app (op n)) =
      Φ.map (C := X.Modules) (e.hom.app (op (n + 1))) ≫
        Φ.map (C := X.Modules) (G.map (homOfLE (Nat.le_succ n)).op) :=
    (Functor.map_comp _ _ _).symm.trans ((congrArg (fun χ ↦ Φ.map (C := X.Modules) χ)
      (e.hom.naturality (homOfLE (Nat.le_succ n)).op)).trans (Functor.map_comp _ _ _))
  refine (ModuleCat.mono_iff_injective (Φ.map (C := X.Modules) (e.hom.app (op n)))).1 inferInstance ?_
  exact ((congrArg (fun χ ↦ χ.hom b) hnat).trans (h _ h1)).trans
    (map_zero (Φ.map (C := X.Modules) (e.hom.app (op n))).hom).symm

end Situation

section Cone

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory
  Stacks.SectionRingGeometric.schemePreadditive
  Stacks.SectionRingGeometric.schemeTensorRightAdditive

attribute [local instance] ProjectiveSpectrum.isPrime mulCommutativeRingCatSheaf

variable {X : Scheme.{u}} (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L]
  (hL : Stacks.Ample.IsAmple X L) [IsIso (projHomOfIsAmple L hL)] (s : Γ(L, ⊤))

/-- If `t` is regular on the system of sheaves of `(T_n)`, a fraction of degree `0` of `T_{n+1}` killed by the ratio of
`t` goes to `0` in `T_n`. -/
theorem map_degreeZero_eq_zero (T : ℕᵒᵖ ⥤ GradedModuleCat.{u, u, u} (grading L))
    (hT : IsRegularAlong (zeroScheme X L s) (T ⋙ restrictedTildeFunctor L hL)) (n : ℕ) (ch : ConsecutiveChart L)
    (z : GradedModuleDegreeZeroLocalization (grading L) (T.obj (op (n + 1))).grade ch.gR)
    (hz : chartRatioOf L s ch • z = 0) :
    LocalizedModule.map (Submonoid.powers ch.gR) (T.map (homOfLE (Nat.le_succ n)).op).toLinearMap
      (z : LocalizedModule.Away ch.gR (T.obj (op (n + 1))).carrier) = 0 := by
  obtain ⟨σ, rfl⟩ := (chartSectionsOf L hL (T.obj (op (n + 1))) ch.prod ch.deg_pos).surjective z
  have hbσ : Stacks.SectionRingChartMap.chartRingMap L ch.prod le_rfl (chartRatioOf L s ch) • σ = 0 := by
    apply (chartSectionsOf L hL (T.obj (op (n + 1))) ch.prod ch.deg_pos).injective
    exact (chartSectionsOf_smul L hL (T.obj (op (n + 1))) ch.prod ch.deg_pos (chartRatioOf L s ch) σ).trans
      (hz.trans (map_zero _).symm)
  have h4 : ((restrictedTildeFunctor L hL).map (T.map (homOfLE (Nat.le_succ n)).op)).app (nvOpen L ch.prod) σ = 0 :=
    hT.map_eq_zero n (ch.affineOpen hL) _ (zeroScheme_ideal_consecutiveChart L hL s ch) σ hbσ
  have h6 := coe_chartSectionsOf_map L hL (T.map (homOfLE (Nat.le_succ n)).op) ch.prod ch.deg_pos σ
  rw [h4, map_zero] at h6
  exact h6.symm

include hL in
/-- If `t` is regular on the system of sheaves of `(T_n)`, an element of `T_{n+1}` killed by `t` goes to an element of
`T_n` killed by a power of the section that defines a chart. -/
theorem exists_pow_smul_transition_eq_zero (T : ℕᵒᵖ ⥤ GradedModuleCat.{u, u, u} (grading L))
    (hT : IsRegularAlong (zeroScheme X L s) (T ⋙ restrictedTildeFunctor L hL)) (n : ℕ) (ch : ConsecutiveChart L)
    (x : (T.obj (op (n + 1))).carrier) (hx : sectionElt L s • x = 0) :
    ∃ p : ℕ, ch.gR ^ p • (T.map (homOfLE (Nat.le_succ n)).op).toLinearMap x = 0 :=
  exists_pow_smul_map_eq_zero (𝓜 := (T.obj (op (n + 1))).grade) ch.cR_mem ch.bR_mem ch.cR_mul_bR
    (sectionElt_mem L s) (T.map (homOfLE (Nat.le_succ n)).op).toLinearMap
    (fun z hz hw ↦ map_degreeZero_eq_zero L hL s T hT n ch ⟨z, hz⟩ (Subtype.ext hw)) hx

variable [IsNoetherianRing (sectionRing L)] [IsLocallyNoetherian X]

/-- The sheaves on the cone of a system `(T_n)` of graded modules. -/
abbrev coneSheafFunctor : GradedModuleCat.{u, u, u} (grading L) ⥤ (coneSituation L s).U.toScheme.Modules :=
  GradedModuleCat.toModuleCat (grading L) ⋙ tilde.functor (CommRingCat.of (coneSituation L s).A) ⋙
    Scheme.Modules.restrictFunctor (coneSituation L s).U.ι

include hL in
/-- If `t` is regular on the system of sheaves of `(T_n)`, then, on the cone, the transition maps kill what `t` kills. -/
theorem stalk_coneSheaf_eq_zero (T : ℕᵒᵖ ⥤ GradedModuleCat.{u, u, u} (grading L))
    (hT : IsRegularAlong (zeroScheme X L s) (T ⋙ restrictedTildeFunctor L hL)) (n : ℕ)
    (y : (coneSituation L s).U.toScheme)
    (b : (modulesStalkFunctor (coneSituation L s).U.toScheme y).obj ((coneSheafFunctor L s).obj (T.obj (op (n + 1)))))
    (hb : ((modulesStalkFunctor (coneSituation L s).U.toScheme y).map
      ((mulBySection (coneSituation L s) (sectionElt L s)).app
        ((coneSheafFunctor L s).obj (T.obj (op (n + 1)))))).hom b = 0) :
    ((modulesStalkFunctor (coneSituation L s).U.toScheme y).map (C := (coneSituation L s).U.toScheme.Modules)
      ((coneSheafFunctor L s).map (T.map (homOfLE (Nat.le_succ n)).op))).hom b = 0 := by
  let R : CommRingCat.{u} := CommRingCat.of (coneSituation L s).A
  let M : ModuleCat.{u} R := (GradedModuleCat.toModuleCat (grading L)).obj (T.obj (op (n + 1)))
  let N : ModuleCat.{u} R := (GradedModuleCat.toModuleCat (grading L)).obj (T.obj (op n))
  let φ : M ⟶ N := (GradedModuleCat.toModuleCat (grading L)).map (T.map (homOfLE (Nat.le_succ n)).op)
  let f : R := sectionElt L s
  have hmul : (mulBySection (coneSituation L s) (sectionElt L s)).app
      ((coneSheafFunctor L s).obj (T.obj (op (n + 1)))) =
      (Scheme.Modules.restrictFunctor (coneSituation L s).U.ι).map (tilde.map (f • 𝟙 M)) := by
    refine Eq.trans ?_ (congrArg (Scheme.Modules.restrictFunctor (coneSituation L s).U.ι).map
      (tilde_map_smul_id M f)).symm
    exact (restrictFunctor_map_mulBySpec (coneSituation L s).U f ((tilde.functor R).obj M)).symm
  have hb' : (Scheme.Modules.toPresheaf _ ⋙ TopCat.Presheaf.stalkFunctor Ab.{u} y).map
      ((Scheme.Modules.restrictFunctor (coneSituation L s).U.ι).map (tilde.map (f • 𝟙 M))) b = 0 := by
    rw [hmul] at hb
    exact hb
  have hz : ∀ x : M, (f • 𝟙 M).hom x = 0 → ∀ y : (coneSituation L s).U.toScheme,
      ∃ g : R, g ∉ ((coneSituation L s).U.ι.base y).asIdeal ∧ g • φ.hom x = 0 := by
    intro x hx y
    obtain ⟨ch, hch⟩ := exists_consecutiveChart_notMem hL ((coneSituation L s).U.ι.base y).asIdeal
      ((coneSituation L s).U.ι.base y).isPrime (not_irrelevant_le_coneSituation L s y)
    obtain ⟨p, hp⟩ := exists_pow_smul_transition_eq_zero L hL s T hT n ch x hx
    refine ⟨ch.gR ^ p, fun hmem ↦ hch ?_, hp⟩
    exact ((coneSituation L s).U.ι.base y).isPrime.mem_of_pow_mem p hmem
  have h3 := stalk_map_tilde_eq_zero φ (f • 𝟙 M) (coneSituation L s).U hz y b hb'
  exact h3

/-- The system on the cone, without truncation. -/
def coneSystemSheafIso (F : Stacks.Coherent.CoherentAdicSystems (zeroScheme X L s))
    (hfin : ∀ n : ℕ, Module.Finite (sectionRing L) (Stacks.TwistedSections.twistModule (F.obj.obj (op n)) L)) :
    (coneSystem L hL s F hfin).obj ≅
      twistedSectionsSystem L F.obj (isCoherent_obj L s F) ⋙ coneSheafFunctor L s :=
  coneSystemPresIso L hL s F hfin ≪≫
    (@asIso _ _ _ _ _ (isIso_whiskerRight_truncatedSystemπ L hL s _
      (isCoherentAdicSystem_twistedSectionsSystem L hL s F))).symm

/-- If `t` is `F̂`-regular, the sequences `0 → F_n → F_{n+1} → F_0 → 0` on the cone are exact. -/
theorem hasPrincipalShortExactSequences_coneSystem (F : Stacks.Coherent.CoherentAdicSystems (zeroScheme X L s))
    (hF : IsRegularAlong (zeroScheme X L s) F.obj)
    (hfin : ∀ n : ℕ, Module.Finite (sectionRing L) (Stacks.TwistedSections.twistModule (F.obj.obj (op n)) L)) :
    HasPrincipalShortExactSequences (coneSituation L s) (coneSystem L hL s F hfin) (sectionElt L s) := by
  have hf : sectionElt L s ∈ (coneSituation L s).I := Ideal.mem_span_singleton_self _
  exact hasPrincipalShortExactSequences_of_shortExact (coneSituation L s) (coneSystem L hL s F hfin) hf fun n ↦
    shortExact_principalShortComplex_of_stalk (coneSituation L s) (coneSystem L hL s F hfin) hf rfl n
      fun y ↦ stalk_map_eq_zero_of_iso (coneSystemSheafIso L hL s F hfin)
        (mulBySection (coneSituation L s) (sectionElt L s)) n y
        fun b hb ↦ stalk_coneSheaf_eq_zero L hL s _
          (hF.of_iso (twistedSectionsSystemIso L hL F.obj (isCoherent_obj L s F))) n y b hb

end Cone

end SGA.SGA2.ExposeXII
