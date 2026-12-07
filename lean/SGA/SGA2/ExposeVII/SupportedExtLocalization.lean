/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeVI.AffineSupportedExt
import SGA.SGA2.ExposeV.GlobalProjectiveDimension
import SGA.SGA2.ExposeV.ModuleExtLocalization
import SGA.SGA2.ExposeIII.DepthLocalCohomology

/-!
# SGA 2, VII.2.1: the algebra

Let `R` be noetherian, `M` a finite module, `I` an ideal, `L(N) = Hom_R(M, Γ_I N)` and `p` a prime
such that `R_p` is regular of dimension `d`. Then `RⁱL(N)` is zero at `p` for `i > d`
(`notMem_support_rightDerived_supportedHom`), for every module `N`.

Proof. Let `0 → N → E → N' → 0` be exact with `E` injective, and suppose that `Ext¹(T_p, N_p) = 0`
for every finite `T`. A map `M → Γ_I N'` factors through `T = M / IᵏM` for some `k`; after
localization it lifts to `T_p → E_p`, and after multiplication by some `s ∉ p` the lift comes from a
map `T → E`. So `R¹L(N)`, the cokernel of `L(E) → L(N')`, is zero at `p`. Higher degrees follow by
shifting. -/

noncomputable section

universe u

open CategoryTheory Limits Opposite

namespace SGA.SGA2.ExposeVII

set_option backward.isDefEq.respectTransparency false

open SGA.SGA2.ExposeVI

variable {R : CommRingCat.{u}}

/-- `Extⁱ(T_p, N_p) = 0` for every finite module `T`. -/
def LocalExtVanishes (p : PrimeSpectrum R) (N : ModuleCat.{u} R) (i : ℕ) : Prop :=
  ∀ (T : ModuleCat.{u} R) [Module.Finite R T],
    Subsingleton (Abelian.Ext (T.localizedModule p.asIdeal.primeCompl)
      (N.localizedModule p.asIdeal.primeCompl) i)

/-- An injective module over a noetherian ring has no higher local Ext. -/
theorem localExtVanishes_of_injective [IsNoetherianRing R] (p : PrimeSpectrum R)
    (E : ModuleCat.{u} R) [Injective E] (i : ℕ) : LocalExtVanishes p E (i + 1) := by
  intro T _
  rw [← ExposeIII.isZero_moduleExt_iff_subsingleton_ext, ModuleCat.isZero_iff_subsingleton]
  refine (ExposeV.localizedModule_ext_subsingleton_iff p.asIdeal.primeCompl T E (i + 1)).mp ?_
  have h0 : IsZero (((_root_.Ext R (ModuleCat.{u} R) (i + 1)).obj (op T)).obj E) :=
    (ExposeIII.isZero_moduleExt_iff_subsingleton_ext T E (i + 1)).mpr
      ⟨fun a b => (Abelian.Ext.eq_zero_of_injective a).trans
        (Abelian.Ext.eq_zero_of_injective b).symm⟩
  have : Subsingleton (ExposeV.moduleExtValue T E (i + 1)) :=
    ModuleCat.isZero_iff_subsingleton.mp h0
  exact LocalizedModule.instSubsingleton _

/-- The local Ext of the third term of `0 → N → E → N' → 0`, with `E` injective. -/
theorem localExtVanishes_shift [IsNoetherianRing R] (p : PrimeSpectrum R)
    {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact) [Injective S.X₂] (i : ℕ)
    (h : LocalExtVanishes p S.X₁ (i + 2)) : LocalExtVanishes p S.X₃ (i + 1) := by
  intro T _
  have hSp : (S.map (ModuleCat.localizedModuleFunctor p.asIdeal.primeCompl)).ShortExact :=
    hS.map_of_exact _
  have h1 : Subsingleton (Abelian.Ext (T.localizedModule p.asIdeal.primeCompl)
      (S.X₁.localizedModule p.asIdeal.primeCompl) (i + 2)) := h T
  have h2 : Subsingleton (Abelian.Ext (T.localizedModule p.asIdeal.primeCompl)
      (S.X₂.localizedModule p.asIdeal.primeCompl) (i + 1)) :=
    localExtVanishes_of_injective p S.X₂ i T
  refine ⟨fun a b => ?_⟩
  have key : ∀ x : Abelian.Ext (T.localizedModule p.asIdeal.primeCompl)
      (S.X₃.localizedModule p.asIdeal.primeCompl) (i + 1), x = 0 := fun x => by
    obtain ⟨y, hy⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hSp x (n₁ := i + 2) rfl
      (h1.elim _ _)
    rw [← hy, h2.elim y 0]
    exact Abelian.Ext.zero_comp ..
  rw [key a, key b]

/-- If `Ext¹(T_p, N_p) = 0`, maps `T_p → N'_p` lift to `T_p → E_p`. -/
theorem exists_lift_localized (p : PrimeSpectrum R) {S : ShortComplex (ModuleCat.{u} R)}
    (hS : S.ShortExact) (h : LocalExtVanishes p S.X₁ 1) (T : ModuleCat.{u} R) [Module.Finite R T]
    (g : T.localizedModule p.asIdeal.primeCompl ⟶ S.X₃.localizedModule p.asIdeal.primeCompl) :
    ∃ ψ : T.localizedModule p.asIdeal.primeCompl ⟶ S.X₂.localizedModule p.asIdeal.primeCompl,
      ψ ≫ ModuleCat.localizedModuleMap p.asIdeal.primeCompl S.g = g := by
  have hSp : (S.map (ModuleCat.localizedModuleFunctor p.asIdeal.primeCompl)).ShortExact :=
    hS.map_of_exact _
  have h1 : Subsingleton (Abelian.Ext (T.localizedModule p.asIdeal.primeCompl)
      (S.X₁.localizedModule p.asIdeal.primeCompl) 1) := h T
  obtain ⟨y, hy⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hSp (Abelian.Ext.mk₀ g) (n₁ := 1) rfl
    (h1.elim _ _)
  obtain ⟨ψ, rfl⟩ := (Abelian.Ext.mk₀_bijective _ _).2 y
  refine ⟨ψ, (Abelian.Ext.mk₀_bijective _ _).1 ?_⟩
  rw [← hy, Abelian.Ext.mk₀_comp_mk₀]
  rfl

/-- **The lifting lemma.** Let `0 → N → E → N' → 0` be exact over a noetherian ring with
`Ext¹(T_p, N_p) = 0` for finite `T`. Then for every `k : M → Γ_I N'`, `M` finite, some multiple `s •
k` with `s ∉ p` lifts to a map `M → Γ_I E`. -/
theorem exists_smul_lift_supportedHom [IsNoetherianRing R] (I : Ideal R) (p : PrimeSpectrum R)
    {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact) (h : LocalExtVanishes p S.X₁ 1)
    (M : ModuleCat.{u} R) [Module.Finite R M] (k : M →ₗ[R] ExposeII.powerTorsion I S.X₃) :
    ∃ s ∉ p.asIdeal, ∃ k' : M →ₗ[R] ExposeII.powerTorsion I S.X₂,
      (ExposeII.powerTorsionMap I S.g.hom).comp k' = s • k := by
  let Sp := p.asIdeal.primeCompl
  -- `k` is killed by a power of `I`
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ a ∈ I ^ m, ∀ x : M, a • k x = 0 := by
    obtain ⟨m, hm⟩ := ExposeII.exists_le_torsionBySet_pow_of_fg I
      (LinearMap.range ((ExposeII.powerTorsion I S.X₃).subtype.comp k))
      (Module.Finite.iff_fg.mp inferInstance) (by rintro _ ⟨x, rfl⟩; exact (k x).property)
    refine ⟨m, fun a ha x => Subtype.ext ?_⟩
    exact (Submodule.mem_torsionBySet_iff _ _).mp (hm ⟨x, rfl⟩) ⟨a, ha⟩
  let T : Submodule R M := (I ^ m) • ⊤
  let q : M →ₗ[R] M ⧸ T := T.mkQ
  have hT : T ≤ LinearMap.ker ((ExposeII.powerTorsion I S.X₃).subtype.comp k) := by
    refine Submodule.smul_le.mpr fun a ha x _ => ?_
    have := hm a ha x
    simpa using congrArg Subtype.val this
  let TT : ModuleCat.{u} R := ModuleCat.of R (M ⧸ T)
  let kb : TT →ₗ[R] S.X₃ := T.liftQ ((ExposeII.powerTorsion I S.X₃).subtype.comp k) hT
  have : Module.Finite R TT := inferInstanceAs (Module.Finite R (M ⧸ T))
  have : Module.FinitePresentation R TT := Module.finitePresentation_of_finite _ _
  obtain ⟨ψ, hψ⟩ := exists_lift_localized p hS h TT
    (ModuleCat.localizedModuleMap Sp (ModuleCat.ofHom kb : TT ⟶ S.X₃))
  let ψ' : TT →ₗ[R] S.X₂.localizedModule Sp :=
    (ψ.hom.restrictScalars R).comp (TT.localizedModuleMkLinearMap Sp)
  obtain ⟨f, s, hf⟩ := Module.FinitePresentation.exists_lift_of_isLocalizedModule Sp
    (S.X₂.localizedModuleMkLinearMap Sp) ψ'
  -- the two maps `T → N'` agree after localization
  have hcomp : (S.X₃.localizedModuleMkLinearMap Sp) ∘ₗ (S.g.hom ∘ₗ f) =
      (S.X₃.localizedModuleMkLinearMap Sp) ∘ₗ ((s : R) • kb) := by
    refine LinearMap.ext fun x => ?_
    have h1 : ∀ y, (ModuleCat.localizedModuleMap Sp S.g).hom
        (S.X₂.localizedModuleMkLinearMap Sp y) =
          S.X₃.localizedModuleMkLinearMap Sp (S.g.hom y) := fun y =>
      IsLocalizedModule.map_apply Sp (S.X₂.localizedModuleMkLinearMap Sp)
        (S.X₃.localizedModuleMkLinearMap Sp) S.g.hom y
    have hTT : IsLocalizedModule Sp (TT.localizedModuleMkLinearMap Sp) :=
      ModuleCat.localizedModule_isLocalizedModule TT Sp
    have h2 : (ModuleCat.localizedModuleMap Sp (ModuleCat.ofHom kb : TT ⟶ S.X₃)).hom
        (TT.localizedModuleMkLinearMap Sp x) = S.X₃.localizedModuleMkLinearMap Sp (kb x) :=
      IsLocalizedModule.map_apply Sp (TT.localizedModuleMkLinearMap Sp)
        (S.X₃.localizedModuleMkLinearMap Sp) kb x
    have h3 : S.X₂.localizedModuleMkLinearMap Sp (f x) =
        (s : R) • ψ.hom (TT.localizedModuleMkLinearMap Sp x) := LinearMap.congr_fun hf x
    have h4 : (ModuleCat.localizedModuleMap Sp S.g).hom
        (ψ.hom (TT.localizedModuleMkLinearMap Sp x)) = S.X₃.localizedModuleMkLinearMap Sp (kb x) :=
      (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hψ) _).trans h2
    have h5 : (ModuleCat.localizedModuleMap Sp S.g).hom
        ((s : R) • ψ.hom (TT.localizedModuleMkLinearMap Sp x)) =
          (s : R) • (ModuleCat.localizedModuleMap Sp S.g).hom
            (ψ.hom (TT.localizedModuleMkLinearMap Sp x)) :=
      ((ModuleCat.localizedModuleMap Sp S.g).hom.restrictScalars R).map_smul _ _
    calc S.X₃.localizedModuleMkLinearMap Sp (S.g.hom (f x))
        = (ModuleCat.localizedModuleMap Sp S.g).hom (S.X₂.localizedModuleMkLinearMap Sp (f x)) :=
          (h1 _).symm
      _ = (s : R) • S.X₃.localizedModuleMkLinearMap Sp (kb x) := by rw [h3, h5, h4]
      _ = S.X₃.localizedModuleMkLinearMap Sp ((s : R) • kb x) := (map_smul _ _ _).symm
  obtain ⟨t, ht⟩ := Module.Finite.exists_smul_of_comp_eq_of_isLocalizedModule Sp
    (S.X₃.localizedModuleMkLinearMap Sp) (S.g.hom ∘ₗ f) ((s : R) • kb) hcomp
  refine ⟨(t : R) * s, (Sp.mul_mem t.property s.property : (t : R) * s ∈ Sp), ?_⟩
  let l : M →ₗ[R] S.X₂ := (t : R) • (f ∘ₗ q)
  have hl : ∀ x, l x ∈ ExposeII.powerTorsion I S.X₂ := by
    intro x
    refine Submodule.mem_iSup_of_mem m ((Submodule.mem_torsionBySet_iff _ _).mpr fun a => ?_)
    have hx : q ((a : R) • x) = 0 :=
      (Submodule.Quotient.mk_eq_zero T).mpr (Submodule.smul_mem_smul a.property trivial)
    rw [← map_smul]
    change (t : R) • f (q ((a : R) • x)) = 0
    rw [hx, map_zero, smul_zero]
  refine ⟨l.codRestrict _ hl, LinearMap.ext fun x => Subtype.ext ?_⟩
  have hx := LinearMap.congr_fun ht (q x)
  change S.g.hom ((t : R) • f (q x)) = ((t : R) * s) • (k x : S.X₃)
  rw [map_smul, mul_smul]
  exact hx

/-- `N ↦ Hom_R(M, Γ_I N)` is left exact. -/
theorem supportedHomFunctor_preservesFiniteLimits [IsNoetherianRing R] (I : Ideal R)
    (M : ModuleCat.{u} R) [Module.Finite R M] :
    PreservesFiniteLimits (supportedHomFunctor I M) := by
  have h1 : PreservesFiniteLimits (AlgebraicGeometry.tilde.functor R ⋙
      schemeClosedHomFunctor (AlgebraicGeometry.tilde M) (ExposeII.affineSupportClosed I)) :=
    comp_preservesFiniteLimits _ _
  have h2 : PreservesFiniteLimits (supportedHomFunctor I M ⋙ AlgebraicGeometry.tilde.functor R) :=
    preservesFiniteLimits_of_natIso (schemeClosedHomTildeIso I M)
  exact preservesFiniteLimits_of_reflects_of_preserves (supportedHomFunctor I M)
    (AlgebraicGeometry.tilde.functor R)

/-- If `d : A₀ → C` is onto and kills the image of `f₀ : B₀ → A₀`, and every element of `A₀ ≅ A` has
a multiple by some `s ∉ p` coming from `B₀ ≅ B`, then every element of `C` is killed by some `s ∉
p`. -/
theorem exists_smul_eq_zero_of_lift (p : PrimeSpectrum R) {A₀ B₀ A B C : ModuleCat.{u} R}
    (eA : A₀ ≅ A) (eB : B₀ ≅ B) (f₀ : B₀ ⟶ A₀) (f : B ⟶ A) (hf : eB.inv ≫ f₀ = f ≫ eA.inv)
    (d : A₀ ⟶ C) (hd : Epi d) (hz : f₀ ≫ d = 0)
    (hl : ∀ k : A, ∃ s ∉ p.asIdeal, ∃ k' : B, f.hom k' = s • k) (m : C) :
    ∃ s ∉ p.asIdeal, s • m = 0 := by
  obtain ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective d).mp hd m
  obtain ⟨s, hs, k', hk'⟩ := hl (eA.hom.hom y)
  refine ⟨s, hs, ?_⟩
  have h1 : eA.inv.hom (eA.hom.hom y) = y := ConcreteCategory.congr_hom eA.hom_inv_id y
  have h2 : f₀.hom (eB.inv.hom k') = s • y := by
    have h := ConcreteCategory.congr_hom hf k'
    have h' : f₀.hom (eB.inv.hom k') = eA.inv.hom (f.hom k') := h
    rw [h', hk', map_smul, h1]
  have h3 : d.hom (s • y) = s • m := (d.hom.map_smul s y).trans (congrArg (s • ·) hy)
  rw [← h3, ← h2]
  exact ConcreteCategory.congr_hom hz (eB.inv.hom k')

/-- If `Extⁱ⁺¹(T_p, N_p) = 0` for every finite `T`, then every element of `Rⁱ⁺¹L(N)`, where
`L = Hom_R(M, Γ_I -)`, is killed by an element outside `p`. -/
theorem exists_smul_eq_zero_rightDerived [IsNoetherianRing R] (I : Ideal R) (p : PrimeSpectrum R)
    (M : ModuleCat.{u} R) [Module.Finite R M] (i : ℕ) :
    ∀ (N : ModuleCat.{u} R), LocalExtVanishes p N (i + 1) →
      ∀ m : ((supportedHomFunctor I M).rightDerived (i + 1)).obj N, ∃ s ∉ p.asIdeal, s • m = 0 := by
  have := supportedHomFunctor_preservesFiniteLimits I M
  induction i with
  | zero =>
    intro N h m
    let S : ShortComplex (ModuleCat.{u} R) :=
      ShortComplex.mk (Injective.ι N) (cokernel.π (Injective.ι N)) (cokernel.condition _)
    have hS : S.ShortExact := { exact := S.exact_of_g_is_cokernel (cokernelIsCokernel _) }
    let δ := Stacks.Cohomology.RightDerivedCoEdge.rδ (supportedHomFunctor I M)
    have hE : IsZero (((supportedHomFunctor I M).rightDerived 1).obj S.X₂) :=
      (supportedHomFunctor I M).isZero_rightDerived_obj_injective_succ 0 (Injective.under N)
    let d : ((supportedHomFunctor I M).rightDerived 0).obj S.X₃ ⟶
        ((supportedHomFunctor I M).rightDerived 1).obj N := δ.δ hS 0
    have hepi : Epi d := (δ.exact_δ₂ hS 0).epi_f (hE.eq_of_tgt _ _)
    have hzero : ((supportedHomFunctor I M).rightDerived 0).map S.g ≫ d = 0 := δ.map_g_δ hS 0
    let e := (supportedHomFunctor I M).rightDerivedZeroIsoSelf
    exact exists_smul_eq_zero_of_lift p (e.app S.X₃) (e.app S.X₂)
      (((supportedHomFunctor I M).rightDerived 0).map S.g) ((supportedHomFunctor I M).map S.g)
      (e.inv.naturality S.g).symm d hepi hzero
      (fun k => exists_smul_lift_supportedHom I p hS h M k) m
  | succ i ih =>
    intro N h m
    let S : ShortComplex (ModuleCat.{u} R) :=
      ShortComplex.mk (Injective.ι N) (cokernel.π (Injective.ι N)) (cokernel.condition _)
    have hS : S.ShortExact := { exact := S.exact_of_g_is_cokernel (cokernelIsCokernel _) }
    have : Injective S.X₂ := inferInstanceAs (Injective (Injective.under N))
    let δ := Stacks.Cohomology.RightDerivedCoEdge.rδ (supportedHomFunctor I M)
    have hE : IsZero (((supportedHomFunctor I M).rightDerived (i + 2)).obj S.X₂) :=
      (supportedHomFunctor I M).isZero_rightDerived_obj_injective_succ (i + 1) (Injective.under N)
    let d : ((supportedHomFunctor I M).rightDerived (i + 1)).obj S.X₃ ⟶
        ((supportedHomFunctor I M).rightDerived (i + 2)).obj N := δ.δ hS (i + 1)
    have hepi : Epi d := (δ.exact_δ₂ hS (i + 1)).epi_f (hE.eq_of_tgt _ _)
    obtain ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective d).mp hepi m
    obtain ⟨s, hs, hsy⟩ := ih S.X₃ (localExtVanishes_shift p hS i h) y
    refine ⟨s, hs, ?_⟩
    have h1 : d.hom (s • y) = s • m := (d.hom.map_smul s y).trans (congrArg (s • ·) hy)
    rw [← h1, hsy, map_zero]

/-- Over a noetherian ring, if `R_p` is regular of dimension `d`, then every element of `RⁱL(N)`,
`i > d`, is killed by an element outside `p`. -/
theorem exists_smul_eq_zero_rightDerived_of_regular [IsNoetherianRing R] (I : Ideal R)
    (p : PrimeSpectrum R) (hp : IsRegularLocalRing (Localization.AtPrime p.asIdeal)) (d : ℕ)
    (hd : ringKrullDim (Localization.AtPrime p.asIdeal) = d)
    (M : ModuleCat.{u} R) [Module.Finite R M] (N : ModuleCat.{u} R) (i : ℕ) (hi : d < i)
    (m : ((supportedHomFunctor I M).rightDerived i).obj N) : ∃ s ∉ p.asIdeal, s • m = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  refine exists_smul_eq_zero_rightDerived I p M j N (fun T _ => ?_) m
  have : IsRegularLocalRing (Localization p.asIdeal.primeCompl) := hp
  exact ExposeV.regularLocal_ext_subsingleton_of_gt d hd _ _ (j + 1) hi

end SGA.SGA2.ExposeVII
