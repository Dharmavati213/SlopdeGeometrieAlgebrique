/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeVI.AffineLocalCohomologySheaf
import SGA.SGA2.ExposeVI.SupportedExtSupport
import SGA.SGA2.ExposeVII.SupportedExtLocalization
import SGA.Foundations.Cohomology.CompositeFirstDegree
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Mathlib.RingTheory.Filtration

/-!
# SGA 2, VII.1.1 on a noetherian affine scheme: one degree only

`R` is a noetherian ring, `I` an ideal, `Y = V(I)`, `M` a finite module and `N` any module. VII.1.1 says: if
`Extⁿ⁻¹(T, N) = 0` for all finite modules `T` with support in `Y`, then `ℰxtⁿ_Z(M~, N~) = ℋom(M~, ℋⁿ_Y(N~))`.

* `ExtVanishesOnTorsion I N n`: the hypothesis, in degree `n`;
* `rightDerivedSupportedHomIso`: the formula for modules;
* `schemeClosedExtIsoHomOfExtVanishes`: the formula for sheaves.

SGA asks that `Y ⊇ Supp(F) ∩ Z`. This is not enough: for `Z = ∅`, `Y = X`, `F = G = 𝒪_X` and `n = 0`, the left side is `0` and the
right side is `𝒪_X`. The proof of SGA needs `Supp(F) ∩ Y = Supp(F) ∩ Z`, and VII.1.2 uses it only in this case.

The degrees `n = 0` and `n = 1` are not here: there the hypothesis says that `ℋⁱ_Y(G) = 0` for all `i < n`, and VII.1.2 applies
(`closedExtIsoHomLocalCohomology`).

The proof. Let `K` be the part with support in `Y` of an injective resolution of `N`. The hypothesis says that the kernel of
`Kⁿ⁻¹ → Kⁿ` is an injective module. So this map is split, and every additive functor keeps its cokernel.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry Abelian
open SGA.SGA2.ExposeII SGA.SGA2.ExposeVI

namespace SGA.SGA2.ExposeVII

set_option backward.isDefEq.respectTransparency false

variable {R : CommRingCat.{u}} (I : Ideal R)

/-- `Extⁿ(T, N) = 0` for every finite module `T` killed by a power of `I`. -/
def ExtVanishesOnTorsion (N : ModuleCat.{u} R) (n : ℕ) : Prop :=
  ∀ T : ModuleCat.{u} R, Module.Finite R T → (∃ k : ℕ, ∀ a ∈ I ^ k, ∀ t : T, a • t = 0) → Subsingleton (Ext.{u} T N n)

/-- A power of `I` kills the values of a map from a finite module to a module of `I`-power torsion. -/
theorem exists_pow_smul_eq_zero {P E : Type u} [AddCommGroup P] [Module R P] [Module.Finite R P] [AddCommGroup E]
    [Module R E] (g : P →ₗ[R] powerTorsion I E) : ∃ k : ℕ, ∀ a ∈ I ^ k, ∀ x : P, a • g x = 0 := by
  classical
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top : (⊤ : Submodule R P).FG)
  choose k hk using fun x : P ↦ (mem_powerTorsion_iff I E (g x : E)).1 (g x).2
  refine ⟨s.sup k, fun a ha x ↦ ?_⟩
  have hx : x ∈ Submodule.span R (s : Set P) := hs ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy => exact Subtype.ext (hk y a (Ideal.pow_le_pow_right (Finset.le_sup (f := k) hy) ha))
  | zero => rw [map_zero, smul_zero]
  | add y z _ _ hy hz => rw [map_add, smul_add, hy, hz, add_zero]
  | smul r y _ hy => rw [map_smul, smul_comm, hy, smul_zero]

variable [IsNoetherianRing R] {N : ModuleCat.{u} R}

instance : (powerTorsionFunctor I).PreservesInjectiveObjects where
  injective_obj {E} hE := by
    have := hE
    exact powerTorsion_injective_of_injective I E

/-- The complex of the sections with support in `V(I)` of an injective resolution of `N`. -/
abbrev torsionResolution (J : InjectiveResolution N) : CochainComplex (ModuleCat.{u} R) ℕ :=
  ((powerTorsionFunctor I).mapHomologicalComplex (ComplexShape.up ℕ)).obj J.cocomplex

/-- If `Extᵖ⁺¹(T, N) = 0` for all finite modules `T` killed by a power of `I`, the kernel of `Kᵖ⁺¹ → Kᵖ⁺²` is injective. -/
theorem injective_ker_torsionResolution (J : InjectiveResolution N) {p : ℕ} (h : ExtVanishesOnTorsion I N (p + 1)) :
    Module.Injective R (LinearMap.ker ((torsionResolution I J).d (p + 1) (p + 2)).hom) := by
  let K := torsionResolution I J
  let Z := LinearMap.ker (K.d (p + 1) (p + 2)).hom
  have hdd (x : K.X p) : (K.d (p + 1) (p + 2)).hom ((K.d p (p + 1)).hom x) = 0 :=
    ConcreteCategory.congr_hom (K.d_comp_d p (p + 1) (p + 2)) x
  refine Module.Baer.injective fun 𝔞 g ↦ ?_
  -- a power of `I` kills the values, and by Artin–Rees `g` is zero on `𝔞 ∩ Iᵐ`
  obtain ⟨k, hk⟩ := exists_pow_smul_eq_zero I (P := 𝔞) (E := J.cocomplex.X (p + 1)) (Z.subtype.comp g)
  obtain ⟨c, hc⟩ := Ideal.exists_pow_inf_eq_pow_smul I (𝔞 : Submodule R R)
  let m := k + c
  have hg₀ (x : 𝔞) (hx : (x : R) ∈ I ^ m) : g x = 0 := by
    have h₁ : (x : R) ∈ I ^ (m - c) • (I ^ c • (⊤ : Submodule R R) ⊓ 𝔞) := by
      rw [← hc m (Nat.le_add_left c k)]
      exact ⟨by rw [smul_eq_mul, Ideal.mul_top]; exact hx, x.2⟩
    have h₂ : (x : R) ∈ I ^ k • (𝔞 : Submodule R R) := by
      rw [show m - c = k by omega] at h₁
      exact Submodule.smul_mono le_rfl inf_le_right h₁
    have h₃ : x ∈ I ^ k • (⊤ : Submodule R 𝔞) := by
      have h₄ : (I ^ k • (⊤ : Submodule R 𝔞)).map (𝔞 : Submodule R R).subtype = I ^ k • (𝔞 : Submodule R R) := by
        rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype]
      rw [← h₄] at h₂
      obtain ⟨y, hy, hyx⟩ := h₂
      exact Subtype.ext hyx ▸ hy
    have h₅ : I ^ k • (⊤ : Submodule R 𝔞) ≤ LinearMap.ker g :=
      Submodule.smul_le.2 fun a ha y _ ↦ by
        rw [LinearMap.mem_ker, map_smul]
        exact Subtype.ext (hk a ha y)
    exact h₅ h₃
  -- the finite module `T = 𝔞 / (𝔞 ∩ Iᵐ)`, contained in `R / Iᵐ`
  let W : Submodule R 𝔞 := Submodule.comap (Submodule.subtype (𝔞 : Submodule R R)) ((I ^ m : Ideal R) : Submodule R R)
  let T : ModuleCat.{u} R := ModuleCat.of R (𝔞 ⧸ W)
  let Q : ModuleCat.{u} R := ModuleCat.of R (R ⧸ (I ^ m : Ideal R))
  let ι : T ⟶ Q := ModuleCat.ofHom (W.mapQ (I ^ m : Ideal R) (𝔞 : Submodule R R).subtype le_rfl)
  have hι : Mono ι := by
    refine (ModuleCat.mono_iff_injective _).2 ?_
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.ker_liftQ_eq_bot _ _ _ (by rw [LinearMap.ker_comp, Submodule.ker_mkQ])
  have hT : ∀ a ∈ I ^ m, ∀ t : T, a • t = 0 := by
    intro a ha t
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective W t
    refine (Submodule.Quotient.mk_eq_zero W).2 ?_
    exact Ideal.mul_mem_right _ _ ha
  let f₀ : (𝔞 ⧸ W) →ₗ[R] Z := W.liftQ g fun x hx ↦ hg₀ x hx
  let f : T ⟶ J.cocomplex.X (p + 1) := ModuleCat.ofHom
    ((powerTorsion I (J.cocomplex.X (p + 1))).subtype.comp (Z.subtype.comp f₀))
  have hf : f ≫ J.cocomplex.d (p + 1) (p + 2) = 0 := by
    refine ModuleCat.hom_ext (LinearMap.ext fun t ↦ ?_)
    exact congrArg Subtype.val (f₀ t).2
  -- lift it to the degree `p`
  have hfin : Module.Finite R T := inferInstanceAs (Module.Finite R (𝔞 ⧸ W))
  have hsub := h T hfin ⟨m, hT⟩
  obtain ⟨g₁, hg₁⟩ := (J.extMk_eq_zero_iff f (p + 2) rfl hf p rfl).1 (Subsingleton.elim _ _)
  let g₂ : T ⟶ K.X p := ModuleCat.ofHom (g₁.hom.codRestrict (powerTorsion I (J.cocomplex.X p)) fun t ↦
    (mem_powerTorsion_iff I _ _).2 ⟨m, fun a ha ↦ by rw [← map_smul, hT a ha, map_zero]⟩)
  have hinjK : Injective (K.X p) := (powerTorsionFunctor I).injective_obj (J.cocomplex.X p)
  let l : Q ⟶ K.X p := Injective.factorThru g₂ ι
  have hl : ι ≫ l = g₂ := Injective.comp_factorThru g₂ ι
  refine ⟨((K.d p (p + 1)).hom.codRestrict Z fun x ↦ hdd x).comp (l.hom.comp (Submodule.mkQ (I ^ m : Ideal R))),
    fun x hx ↦ Subtype.ext (Subtype.ext ?_)⟩
  have h₁ : l.hom (Submodule.mkQ (I ^ m : Ideal R) x) = g₂.hom (Submodule.Quotient.mk (p := W) ⟨x, hx⟩) :=
    ConcreteCategory.congr_hom hl (Submodule.Quotient.mk (p := W) ⟨x, hx⟩)
  have h₂ : (powerTorsion I (J.cocomplex.X (p + 1))).subtype
        ((K.d p (p + 1)).hom (l.hom (Submodule.mkQ (I ^ m : Ideal R) x))) =
      (J.cocomplex.d p (p + 1)).hom (g₁.hom (Submodule.Quotient.mk (p := W) ⟨x, hx⟩)) := by
    rw [h₁]
    rfl
  exact h₂.trans (ConcreteCategory.congr_hom hg₁ (Submodule.Quotient.mk (p := W) ⟨x, hx⟩))

/-- In this case the map `Kᵖ⁺¹ → Kᵖ⁺²` is split. -/
theorem exists_regular_torsionResolution (J : InjectiveResolution N) {p : ℕ} (h : ExtVanishesOnTorsion I N (p + 1)) :
    ∃ s : (torsionResolution I J).X (p + 2) ⟶ (torsionResolution I J).X (p + 1),
      (torsionResolution I J).d (p + 1) (p + 2) ≫ s ≫ (torsionResolution I J).d (p + 1) (p + 2) =
        (torsionResolution I J).d (p + 1) (p + 2) := by
  let K := torsionResolution I J
  let Z := LinearMap.ker (K.d (p + 1) (p + 2)).hom
  have hZ : Module.Injective R Z := injective_ker_torsionResolution I J h
  have hZ' : Injective (ModuleCat.of R Z) := Module.injective_object_of_injective_module R Z
  let j : ModuleCat.of R Z ⟶ K.X (p + 1) := ModuleCat.ofHom Z.subtype
  have hj : Mono j := (ModuleCat.mono_iff_injective _).2 Subtype.val_injective
  let ρ : K.X (p + 1) ⟶ ModuleCat.of R Z := Injective.factorThru (𝟙 _) j
  have hρ : j ≫ ρ = 𝟙 _ := Injective.comp_factorThru _ _
  let e : K.X (p + 1) ⟶ K.X (p + 1) := 𝟙 _ - ρ ≫ j
  have hinjK : Injective (K.X (p + 1)) := (powerTorsionFunctor I).injective_obj (J.cocomplex.X (p + 1))
  have hker : LinearMap.ker (K.d (p + 1) (p + 2)).hom ≤ LinearMap.ker e.hom := by
    intro x hx
    have h₁ : ρ.hom x = (⟨x, hx⟩ : Z) := ConcreteCategory.congr_hom hρ (⟨x, hx⟩ : Z)
    change x - Z.subtype (ρ.hom x) = 0
    rw [h₁]
    exact sub_self x
  obtain ⟨s, hs⟩ := exists_linearMap_extension_of_ker_le (K.d (p + 1) (p + 2)).hom e.hom hker
  refine ⟨ModuleCat.ofHom s, ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)⟩
  have h₁ : s ((K.d (p + 1) (p + 2)).hom x) = x - Z.subtype (ρ.hom x) := LinearMap.congr_fun hs x
  change (K.d (p + 1) (p + 2)).hom (s ((K.d (p + 1) (p + 2)).hom x)) = _
  rw [h₁, map_sub]
  have h₂ : (K.d (p + 1) (p + 2)).hom (Z.subtype (ρ.hom x)) = 0 := (ρ.hom x).2
  rw [h₂, sub_zero]

/-- The formula for modules: if `Extᵖ⁺¹(T, N) = 0` for all finite modules `T` killed by a power of `I`, then
`Rᵖ⁺²(B ∘ Γ_I)(N) = B(Hᵖ⁺²_I(N))`, for every left exact additive functor `B`. -/
def rightDerivedPowerTorsionCompIso {D : Type*} [Category D] [Abelian D] (B : ModuleCat.{u} R ⥤ D) [B.Additive]
    [PreservesFiniteLimits B] {p : ℕ} (h : ExtVanishesOnTorsion I N (p + 1)) :
    ((powerTorsionFunctor I ⋙ B).rightDerived (p + 2)).obj N ≅ B.obj ((torsionCohomology I (p + 2)).obj N) := by
  let J := injectiveResolution N
  let K := torsionResolution I J
  have : PreservesColimit (parallelPair (K.sc (p + 2)).f 0) B := by
    obtain ⟨s, hs⟩ := exists_regular_torsionResolution I J h
    have hp : (ComplexShape.up ℕ).prev (p + 2) = p + 1 := by simp
    have key : ∃ t : (K.sc (p + 2)).X₂ ⟶ (K.sc (p + 2)).X₁, (K.sc (p + 2)).f ≫ t ≫ (K.sc (p + 2)).f = (K.sc (p + 2)).f := by
      change ∃ t : K.X (p + 2) ⟶ K.X ((ComplexShape.up ℕ).prev (p + 2)),
        K.d ((ComplexShape.up ℕ).prev (p + 2)) (p + 2) ≫ t ≫ K.d ((ComplexShape.up ℕ).prev (p + 2)) (p + 2) =
          K.d ((ComplexShape.up ℕ).prev (p + 2)) (p + 2)
      rw [hp]
      exact ⟨s, hs⟩
    obtain ⟨t, ht⟩ := key
    exact preservesColimit_parallelPair_of_regular _ t ht B
  have : B.PreservesRightHomologyOf (K.sc (p + 2)) := by
    let hd := (K.sc (p + 2)).rightHomologyData
    have hp : hd.IsPreservedBy B := { f := this, g' := inferInstance }
    exact Functor.PreservesRightHomologyOf.mk' B hd
  exact J.isoRightDerivedObj (powerTorsionFunctor I ⋙ B) (p + 2) ≪≫ (K.sc (p + 2)).mapHomologyIso' B ≪≫
    B.mapIso (J.isoRightDerivedObj (powerTorsionFunctor I) (p + 2)).symm

instance preservesFiniteLimits_affineModuleHomFunctor (M : ModuleCat.{u} R) :
    PreservesFiniteLimits (affineModuleHomFunctor M) := by
  have e : affineModuleHomFunctor M ≅ (linearCoyoneda R (ModuleCat.{u} R)).obj (op M) :=
    NatIso.ofComponents (fun P ↦ (ModuleCat.homLinearEquiv (S := R) (M := M) (N := P)).symm.toModuleIso)
      (fun _ ↦ rfl)
  have : PreservesLimits ((linearCoyoneda R (ModuleCat.{u} R)).obj (op M)) := by
    have : PreservesLimits ((linearCoyoneda R (ModuleCat.{u} R)).obj (op M) ⋙ forget (ModuleCat.{u} R)) :=
      inferInstanceAs (PreservesLimits (coyoneda.obj (op M)))
    exact preservesLimits_of_reflects_of_preserves _ (forget (ModuleCat.{u} R))
  exact preservesFiniteLimits_of_natIso e.symm

/-- **VII.1.1** (corrected) on a noetherian affine scheme, in the degree `n = p + 2`: if `Extⁿ⁻¹(T, N) = 0` for all finite modules `T`
with support in `Y = V(I)`, then `ℰxtⁿ_Z(M~, N~) = ℋom(M~, ℋⁿ_Y(N~))`, for every finite module `M` and every closed subset `Z`
with `Z ∩ Supp(M) = Y ∩ Supp(M)`.

Compared with SGA: `X` is affine; SGA asks only `Z ∩ Supp(M) ⊆ Y`, which is not enough (see the top of this file). For `n = 0` and
`n = 1`, see `closedExtIsoHomLocalCohomology`. -/
def schemeClosedExtIsoHomOfExtVanishes (M : ModuleCat.{u} R) [Module.Finite R M] {p : ℕ}
    (h : ExtVanishesOnTorsion I N (p + 1)) (Z : Closeds (Spec R))
    (hZ : (Z : Set (Spec R)) ∩ schemeModuleSupport (tilde M) =
      (affineSupportClosed I : Set (Spec R)) ∩ schemeModuleSupport (tilde M)) :
    (schemeClosedExt (tilde M) Z (p + 2)).obj (tilde N) ≅
      (schemeHomFunctor (tilde M)).obj ((schemeLocalCohomology (affineSupportClosed I) (p + 2)).obj (tilde N)) :=
  have : Module.FinitePresentation R M := Module.finitePresentation_of_finite _ _
  (schemeClosedExtCongrIso (tilde M) hZ (p + 2)).app (tilde N) ≪≫ schemeClosedExtTildeIso I M (p + 2) N ≪≫
    (tilde.functor R).mapIso (rightDerivedPowerTorsionCompIso I (affineModuleHomFunctor M) h) ≪≫
    (affineInternalHomFunctorIso M).app ((torsionCohomology I (p + 2)).obj N) ≪≫
    (schemeHomFunctor (tilde M)).mapIso (schemeLocalCohomologyTildeIso I (p + 2) N).symm

end SGA.SGA2.ExposeVII
