/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.GAGAProperPoints

/-!
# SGA 1, Exposé XII, 4.4: extensions by sheaves supported at finitely many points

Let `X` be proper over `ℂ` and `0 → 𝓕' → 𝓕 → 𝓒 → 0` an exact sequence of coherent analytic sheaves
on
`X^an`, such that `𝓕'` is algebraic and `𝓒` is killed by a power of an ideal sheaf with finite
support.
Then `𝓕` is algebraic (`isAlgebraic_of_finite_quotient`).

Proof: let `J` be the power of the ideal, so that `J 𝓕 ⊆ 𝓕'`. The map `𝓕 → ℋom(J^an, 𝓕')`,
`t ↦ (b ↦ b t)`, goes to an algebraic sheaf, and its kernel and cokernel are killed by `J`. So its
image
is algebraic. The quotients `𝓕 / J^n 𝓕` are algebraic, and for `n` large `𝓕 → 𝓕 / J^n 𝓕` is
injective on
the kernel (Artin–Rees at finitely many points). So `𝓕` is algebraic (`IsAlgebraic.of_mono_kernel`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry CohomologyAux
open Stacks.AlgebraicGeometry.IdealPowerColimit

namespace AlgebraicGeometry.LocallyRingedSpace.Modules

variable {Y : LocallyRingedSpace.{0}}

/-- `ℋom(A, B) ≅ ℋom(A, B')` for `B ≅ B'`. -/
def sheafHomIso (A : Y.Modules) {B B' : Y.Modules} (e : B ≅ B') : sheafHom A B ≅ sheafHom A B' where
  hom := sheafHomMap (𝟙 A) e.hom
  inv := sheafHomMap (𝟙 A) e.inv
  hom_inv_id := by
    rw [← sheafHomMap_comp, e.hom_inv_id, Category.comp_id, sheafHomMap_id]
  inv_hom_id := by
    rw [← sheafHomMap_comp, e.inv_hom_id, Category.comp_id, sheafHomMap_id]

/-- A map to `ℋom(A, B)` which dies in `ℋom(A, C)` comes from a map to `ℋom(A, A')`, for an exact
sequence `0 → A' → B → C → 0`. -/
lemma exists_lift_sheafHom (A : Y.Modules) {S : ShortComplex Y.Modules} (hS : S.ShortExact)
    {M : Y.Modules} (α : M ⟶ sheafHom A S.X₂) (h : α ≫ sheafHomMap (𝟙 A) S.g = 0) :
    ∃ κ : M ⟶ sheafHom A S.X₁, κ ≫ sheafHomMap (𝟙 A) S.f = α := by
  have := hS.mono_f
  have hex := exact_sheafHomMap A hS
  have : Mono (ShortComplex.mk (sheafHomMap (𝟙 A) S.f) (sheafHomMap (𝟙 A) S.g) (by
      rw [← sheafHomMap_comp, S.zero]
      ext U φ
      rfl)).f := mono_sheafHomMap A S.f
  exact ⟨hex.lift α h, hex.lift_f α h⟩

/-- `ℋom(A, g)` on stalks. -/
lemma homStalkMap_sheafHomMap {A B C : Y.Modules} (g : B ⟶ C) (y : Y)
    (t : (sheafHom A B).presheaf.stalk y) : homStalkMap A C y (stalkMap (sheafHomMap (𝟙 A) g) y t) =
      (stalkMap g y).comp (homStalkMap A B y t) := by
  obtain ⟨V, hyV, φ, rfl⟩ := (sheafHom A B).presheaf.exists_germ_eq t
  rw [stalkMap_germ, homStalkMap_germ, homStalkMap_germ]
  refine LinearMap.ext fun m ↦ ?_
  obtain ⟨W, hWV, hyW, m, rfl⟩ := A.presheaf.exists_le_germ_eq m hyV
  rw [HomOn.stalkMap_germ _ _ _ hWV, LinearMap.comp_apply, HomOn.stalkMap_germ _ _ _ hWV,
    stalkMap_germ]
  rfl

end AlgebraicGeometry.LocallyRingedSpace.Modules

namespace SGA.SGA1.ExposeXII

namespace AnalyticGluing

open LocallyRingedSpace Modules

variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [IsProper (X ↘ Spec (.of ℂ))]

/-- The sheaf Hom of two algebraic sheaves, the first one given by `E`, is algebraic. -/
lemma IsAlgebraic.sheafHom (E : X.Modules) [E.IsCoherent] {𝓕 : (analyticSpace X).Modules}
    (h : IsAlgebraic 𝓕) : IsAlgebraic (Modules.sheafHom ((analytification X).obj E) 𝓕) := by
  have : IsNoetherian X := isNoetherian_of_isProper
  obtain ⟨F, hF, ⟨e⟩⟩ := h
  have hEf := isFinitePresentation_of_isCoherent E
  have hc := LocallyRingedSpace.Modules.isCoherent_sheafHom (Z := X) E F
  obtain ⟨c, -⟩ := LocallyRingedSpace.Modules.sheafHomPullbackStatement (toScheme X)
    flat_stalkMap_toScheme (Y := X.toLocallyRingedSpace) E F
  exact ⟨_, hc, ⟨c ≪≫ sheafHomIso ((analytification X).obj E) e⟩⟩

/-- `u(b) b' = u(b') b` for germs of `E^an`, for an injective map `u : E → 𝒪_X`. -/
lemma anEval_smul_comm {E : X.Modules} (u : E ⟶ unitModule X) [Mono u] (x : analyticSpace X)
    (b b' : ((analytification X).obj E).presheaf.stalk x) :
    anEval u x b • b' = anEval u x b' • b := by
  have hm : Mono ((analytification X).map u) := inferInstance
  have hm' : Mono (anUnitHom u) := mono_comp _ _
  apply injective_stalkMap_of_mono (anUnitHom u) x
  apply (stalkUnitLinearEquiv x).injective
  have h : ∀ c c' : ((analytification X).obj E).presheaf.stalk x,
      stalkUnitLinearEquiv x (stalkMap (anUnitHom u) x (anEval u x c • c')) =
        anEval u x c * anEval u x c' := fun c c' ↦ by
    rw [_root_.map_smul]
    exact _root_.map_smul (stalkUnitLinearEquiv x) _ _
  rw [h, h, mul_comm]

/-- **Extensions by sheaves supported at finitely many points.** Let `0 → 𝓕' → 𝓕 → 𝓒 → 0` be an
exact
sequence of coherent analytic sheaves, with `𝓕'` algebraic and `𝓒` killed by a power of an ideal
sheaf
with finite support. Then `𝓕` is algebraic. -/
theorem isAlgebraic_of_finite_quotient {S : ShortComplex (analyticSpace X).Modules}
    (hS : S.ShortExact) (h𝓕 : S.X₂.IsFinitePresentation) (h₁ : IsAlgebraic S.X₁)
    (I : X.IdealSheafData) (hI : (I.support : Set X).Finite) (k : ℕ) (hk : k ≠ 0)
    (hC : ∀ (x : analyticSpace X), ∀ a ∈ anIdeal I x ^ k, ∀ t : S.X₃.presheaf.stalk x, a • t = 0) :
    IsAlgebraic S.X₂ := by
  have : IsNoetherian X := isNoetherian_of_isProper
  have := hS.mono_f
  have := hS.epi_g
  let ι := powι I k
  have hcoh := isCoherent_idealPow I k
  let A := (analytification X).obj (idealPow I k)
  have hmem : ∀ (x : analyticSpace X) (b : A.presheaf.stalk x), anEval ι x b ∈ anIdeal I x ^ k :=
    fun x b ↦ by
      rw [← range_anEval_pow I k x]
      exact ⟨b, rfl⟩
  have hmem' : ∀ (x : analyticSpace X), ∀ a ∈ anIdeal I x ^ k, ∃ b, anEval ι x b = a :=
    fun x a ha ↦ by
      rw [← range_anEval_pow I k x] at ha
      exact ha
  -- the map `𝓕 → ℋom(J^an, 𝓕')`
  have hzero : act ι S.X₂ ≫ sheafHomMap (𝟙 A) S.g = 0 := by
    refine (cancel_epi (𝟙 S.X₂)).mp ?_
    rw [Category.id_comp, comp_zero]
    have hst : ∀ (x : analyticSpace X) (t : S.X₂.presheaf.stalk x),
        stalkMap (act ι S.X₂ ≫ sheafHomMap (𝟙 A) S.g) x t = 0 := fun x t ↦ by
      rw [stalkMap_comp_apply]
      apply (bijective_homStalkMap A S.X₃ x).1
      rw [homStalkMap_sheafHomMap, map_zero]
      refine LinearMap.ext fun b ↦ ?_
      rw [LinearMap.comp_apply, homStalkMap_act, _root_.map_smul, hC x _ (hmem x b)]
      rfl
    ext V t
    refine TopCat.Presheaf.section_ext (Modules.sheafHom A S.X₃).toAbSheaf V.unop _ _ fun x hx ↦ ?_
    have h := hst x (S.X₂.presheaf.germ V.unop x hx t)
    rw [Modules.stalkMap_germ] at h
    refine Eq.trans h ?_
    exact (map_zero _).symm
  obtain ⟨κ, hκ⟩ := exists_lift_sheafHom A hS (act ι S.X₂) hzero
  have hH : IsAlgebraic (Modules.sheafHom A S.X₁) := IsAlgebraic.sheafHom (idealPow I k) h₁
  have hHf := hH.isFinitePresentation
  -- `S.f (κ t b) = b t`
  have hκb : ∀ (x : analyticSpace X) (t : S.X₂.presheaf.stalk x) (b : A.presheaf.stalk x),
      stalkMap S.f x (homStalkMap A S.X₁ x (stalkMap κ x t) b) = anEval ι x b • t := by
    intro x t b
    have h := homStalkMap_sheafHomMap S.f x (stalkMap κ x t) (A := A)
    rw [← stalkMap_comp_apply, hκ] at h
    rw [← homStalkMap_act, h]
    rfl
  -- the cokernel of `κ` is killed by the ideal
  have hcokf : (cokernel κ).IsFinitePresentation := isFinitePresentation_cokernel κ
  have hcok : IsAlgebraic (cokernel κ) := by
    refine isAlgebraic_of_finite_support I hI k hk _ fun x a ha t ↦ ?_
    obtain ⟨b, rfl⟩ := hmem' x a ha
    obtain ⟨u, rfl⟩ := surjective_stalkMap_of_epi (cokernel.π κ) x t
    have hu : anEval ι x b • u =
        stalkMap κ x (stalkMap S.f x (homStalkMap A S.X₁ x u b)) := by
      apply (bijective_homStalkMap A S.X₁ x).1
      refine LinearMap.ext fun b' ↦ injective_stalkMap_of_mono S.f x ?_
      rw [hκb, ← _root_.map_smul, ← _root_.map_smul, anEval_smul_comm ι x b' b, _root_.map_smul,
        _root_.map_smul]
      rfl
    rw [← _root_.map_smul, hu, ← stalkMap_comp_apply, cokernel.condition, stalkMap_zero_apply]
  -- so the image of `κ` is algebraic
  have himg : IsAlgebraic (Abelian.image κ) := hH.kernel hcok (cokernel.π κ)
  -- the kernel of `κ` is killed by the ideal
  let p := Abelian.factorThruImage κ
  have hker_smul : ∀ (x : analyticSpace X) (t : S.X₂.presheaf.stalk x), stalkMap p x t = 0 →
      ∀ a ∈ anIdeal I x ^ k, a • t = 0 := by
    intro x t ht a ha
    obtain ⟨b, rfl⟩ := hmem' x a ha
    have h0 : stalkMap κ x t = 0 := by
      have e : p ≫ Abelian.image.ι κ = κ := Abelian.image.fac κ
      rw [← e, stalkMap_comp_apply, ht, map_zero]
    rw [← hκb, h0, map_zero, LinearMap.zero_apply, map_zero]
  have himgf := himg.isFinitePresentation
  have hkf : (kernel p).IsFinitePresentation := isFinitePresentation_kernel p
  have hker : IsAlgebraic (kernel p) := by
    refine isAlgebraic_of_finite_support I hI k hk _ fun x a ha t ↦ ?_
    apply injective_stalkMap_of_mono (kernel.ι p) x
    rw [map_zero, _root_.map_smul]
    exact hker_smul x _ (stalkMap_kernel_ι p x t) a ha
  -- Artin–Rees at the points of the support
  have hAR : ∀ x : analyticSpace X, ∃ n : ℕ, ∀ t : S.X₂.presheaf.stalk x,
      t ∈ anIdeal I x ^ (k * n) • (⊤ : Submodule ((analyticSpace X).presheaf.stalk x)
        (S.X₂.presheaf.stalk x)) → (∀ a ∈ anIdeal I x ^ k, a • t = 0) → t = 0 := by
    intro x
    have := (isComparison_toScheme (X := X)).isNoetherianRing_stalk x
    have := module_finite_stalk S.X₂ x
    let T : Submodule ((analyticSpace X).presheaf.stalk x) (S.X₂.presheaf.stalk x) :=
      { carrier := {t | ∀ a ∈ anIdeal I x ^ k, a • t = 0}
        add_mem' := fun ha hb a h ↦ by rw [smul_add, ha a h, hb a h, add_zero]
        zero_mem' := fun a _ ↦ smul_zero a
        smul_mem' := fun c t ht a h ↦ by rw [smul_comm, ht a h, smul_zero] }
    obtain ⟨m, hm⟩ := (anIdeal I x ^ k).exists_pow_inf_eq_pow_smul T
    refine ⟨m + 1, fun t ht ht' ↦ ?_⟩
    rw [pow_mul] at ht
    have h : t ∈ (anIdeal I x ^ k) ^ (m + 1) • ⊤ ⊓ T := ⟨ht, ht'⟩
    rw [hm (m + 1) (Nat.le_succ m), Nat.add_sub_cancel_left, pow_one] at h
    have hle : anIdeal I x ^ k • ((anIdeal I x ^ k) ^ m • ⊤ ⊓ T) ≤ ⊥ :=
      Submodule.smul_le.mpr fun a ha n hn ↦ (Submodule.mem_bot _).mpr (hn.2 a ha)
    exact (Submodule.mem_bot _).mp (hle h)
  choose n hn using hAR
  have hfin : {x : analyticSpace X | (toScheme X).base x ∈ I.support}.Finite :=
    hI.preimage injective_toScheme_base.injOn
  let N := k * (1 + ∑ x ∈ hfin.toFinset, n x)
  have hN : N ≠ 0 := Nat.mul_ne_zero hk (by omega)
  obtain ⟨R, q, hR, hq⟩ := exists_quotient_of_finite I hI N hN S.X₂
  have hmono : Mono (kernel.ι p ≫ q) := by
    refine (mono_iff_stalkFunctor_map_mono _).mpr fun x ↦ (ModuleCat.mono_iff_injective _).mpr
      ((injective_iff_map_eq_zero _).mpr fun t ht ↦ ?_)
    change stalkMap (kernel.ι p ≫ q) x t = 0 at ht
    rw [stalkMap_comp_apply] at ht
    apply injective_stalkMap_of_mono (kernel.ι p) x
    rw [map_zero]
    have hkill := hker_smul x _ (stalkMap_kernel_ι p x t)
    by_cases hx : (toScheme X).base x ∈ I.support
    · refine hn x _ (Submodule.smul_mono_left (Ideal.pow_le_pow_right ?_) (hq x _ ht)) hkill
      refine Nat.mul_le_mul_left k ?_
      have := Finset.single_le_sum (f := n) (fun i _ ↦ Nat.zero_le (n i)) (hfin.mem_toFinset.mpr hx)
      omega
    · have htop : anIdeal I x ^ k = ⊤ := by
        rw [anIdeal_eq_top I x hx, ← Ideal.one_eq_top, one_pow]
      have h1 := hkill 1 (htop ▸ Submodule.mem_top)
      rwa [one_smul] at h1
  exact IsAlgebraic.of_mono_kernel p q hker himg hR

end AnalyticGluing

end SGA.SGA1.ExposeXII
