/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.GAGAProperPairs

/-!
# SGA 1, Exposé XII, 4.4: the map `m' - c m` is injective for most constants `c`

Let `X` be proper over `ℂ`, and suppose that every coherent analytic sheaf on every closed subscheme
`Z ≠ X` is algebraic. Let `I` be an ideal sheaf with affine complement `U`, `f` a function on `U`
which
is not constant, and `𝓕` a coherent analytic sheaf without torsion. The kernel of the map
`(m, m') ↦ m' - c m` on the pairs of `SGA.SGA1.ExposeXII.GAGAProperPairs` is algebraic. If it is not
zero, it has a non-zero section over `U`, and `c` is an eigenvalue of `f`. So it is zero for all `c`
outside a countable set (`mono_pairsMap`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry CohomologyAux
open Stacks.AlgebraicGeometry.IdealPowerColimit

namespace AlgebraicGeometry.LocallyRingedSpace.Modules

variable {X Y : LocallyRingedSpace.{0}} (f : X ⟶ Y) (M : Y.Modules)

/-- The germ of the inverse image of a section does not change under restriction. -/
lemma unitGerm_map {V W : Opens Y} (i : W ⟶ V) (s : M.presheaf.obj (op V)) (x : X)
    (hx : f.base x ∈ W) :
    unitGerm f M (M.presheaf.map i.op s) x hx = unitGerm f M s x (i.le hx) := by
  have h : ((pullbackPushforwardAdjunction f).unit.app M).val.app (op W) (M.presheaf.map i.op s) =
      ((pullback f).obj M).presheaf.map ((Opens.map f.base).map i).op
        (((pullbackPushforwardAdjunction f).unit.app M).val.app (op V) s) :=
    congr($((mapPresheaf ((pullbackPushforwardAdjunction f).unit.app M)).naturality i.op) s)
  refine (congrArg (((pullback f).obj M).presheaf.germ _ x hx) h).trans ?_
  exact ((pullback f).obj M).presheaf.germ_res_apply ((Opens.map f.base).map i) x hx _

/-- Multiplying the germ of the inverse image of a section by a function. -/
lemma unitGerm_smul {V : Opens Y} (a : Y.presheaf.obj (op V)) (s : M.presheaf.obj (op V)) (x : X)
    (hx : f.base x ∈ V) : unitGerm f M (a • s) x hx =
      (f.stalkMap x).hom (Y.presheaf.germ V _ hx a) • unitGerm f M s x hx := by
  have h : ((pullbackPushforwardAdjunction f).unit.app M).val.app (op V) (a • s) =
      a • ((pullbackPushforwardAdjunction f).unit.app M).val.app (op V) s :=
    (((pullbackPushforwardAdjunction f).unit.app M).val.app (op V)).hom.map_smul a s
  refine (congrArg (((pullback f).obj M).presheaf.germ _ x hx) h).trans ?_
  refine (germ_smul ((pullback f).obj M) x ((Opens.map f.base).obj V) hx (f.c.app (op V) a)
    (((pullbackPushforwardAdjunction f).unit.app M).val.app (op V) s)).trans ?_
  exact congrArg (fun r : X.presheaf.stalk x ↦ r • unitGerm f M s x hx)
    (LocallyRingedSpace.stalkMap_germ_apply f V x hx a).symm

/-- The germ of the inverse image of the zero section is zero. -/
lemma unitGerm_zero {V : Opens Y} (x : X) (hx : f.base x ∈ V) :
    unitGerm f M (0 : M.presheaf.obj (op V)) x hx = 0 := by
  rw [unitGerm, map_zero, map_zero]

end AlgebraicGeometry.LocallyRingedSpace.Modules

namespace SGA.SGA1.ExposeXII

namespace AnalyticGluing

open LocallyRingedSpace Modules

section Sections

variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
  [IsSeparated (X ↘ Spec (.of ℂ))]

lemma Kills.of_iso {V : X.Opens} {a : Γ(X, V)} {𝓕 𝓖 : (analyticSpace X).Modules} (h : Kills a 𝓕)
    (e : 𝓖 ≅ 𝓕) : Kills a 𝓖 := fun x hx t ↦ by
  apply injective_stalkMap_of_mono e.hom x
  rw [_root_.map_smul, h x hx, map_zero]

/-- If the function `a` kills `N^an`, it kills the sections of `N`. -/
lemma smul_eq_zero_of_kills (N : X.Modules) {V : X.Opens} (a : Γ(X, V))
    (h : Kills a ((analytification X).obj N)) (s : Γ(N, V)) : a • s = 0 := by
  let P : X.Modules := (Modules.pushforward (toScheme X)).obj ((analytification X).obj N)
  let u : N ⟶ P := unitToScheme N
  have hu : Mono u := mono_unitToScheme N
  apply CohomologyAux.app_injective_of_mono u V
  refine Eq.trans (b := (0 : Γ(P, V))) ?_ (map_zero _).symm
  refine TopCat.Presheaf.section_ext ((analytification X).obj N).toAbSheaf
    ((Opens.map (toScheme X).base).obj V) _ _ fun x hx ↦ ?_
  have h₁ : unitGerm (toScheme X) (Y := X.toLocallyRingedSpace) N (a • s) x hx = 0 :=
    (unitGerm_smul (toScheme X) (Y := X.toLocallyRingedSpace) N a s x hx).trans (h x hx _)
  refine Eq.trans h₁ ?_
  exact (map_zero _).symm

/-- A coherent module without sections over the complement `U` of the support of `I`, `U` affine, is
killed by powers of `I`: every germ of its analytification is. -/
lemma exists_pow_smul_unitGerm (I : X.IdealSheafData) [IsNoetherian X]
    (hU : IsAffineOpen (I.support.compl : X.Opens)) (N : X.Modules) [N.IsQuasicoherent]
    (hN : ∀ s : Γ(N, (I.support.compl : X.Opens)), s = 0) {V : X.Opens} (s : Γ(N, V))
    (x : analyticSpace X) (hx : (toScheme X).base x ∈ V) :
    ∃ j : ℕ, ∀ a ∈ anIdeal I x ^ j,
      a • unitGerm (toScheme X) (Y := X.toLocallyRingedSpace) N s x hx = 0 := by
  have hv : VanishesOff N ((I.support.compl : X.Opens) : Set X)ᶜ :=
    vanishesOff_of_isAffineOpen N hU hN
  obtain ⟨_, ⟨O, hO, rfl⟩, hxO, hOV⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (show (toScheme X).base x ∈ (V : Set X) from hx) (Opens.isOpen _)
  have hOV' : O ≤ V := hOV
  let s' : Γ(N, O) := N.presheaf.map (homOfLE hOV').op s
  -- each function in `I(O)` has a power which kills `s'`
  have h₁ : ∀ c ∈ I.ideal ⟨O, hO⟩, ∃ k : ℕ, c ^ k • s' = 0 := by
    intro c hc
    refine exists_pow_smul_eq_zero N hO c s' (hv _ ?_ _)
    refine Set.disjoint_left.mpr fun z hz hz' ↦ hz' ?_
    intro hzI
    have hzO : z ∈ O := X.basicOpen_le c hz
    rw [SetLike.mem_coe] at hzI
    have := (Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨O, hO⟩) hzO).mp hzI
    exact (Scheme.mem_zeroLocus_iff _ _ _).mp this c hc hz
  let T : Ideal Γ(X, O) := (LinearMap.toSpanSingleton Γ(X, O) Γ(N, O) s').ker
  have h₂ : I.ideal ⟨O, hO⟩ ≤ T.radical := fun c hc ↦ by
    obtain ⟨k, hk⟩ := h₁ c hc
    exact ⟨k, LinearMap.mem_ker.mpr hk⟩
  have hnoeth : IsNoetherianRing Γ(X, O) := IsLocallyNoetherian.component_noetherian ⟨O, hO⟩
  obtain ⟨j, hj⟩ := Ideal.exists_radical_pow_le_of_fg T (IsNoetherian.noetherian _)
  have h₃ : I.ideal ⟨O, hO⟩ ^ j ≤ T := (Ideal.pow_right_mono h₂ j).trans hj
  refine ⟨j, fun a ha ↦ ?_⟩
  rw [anIdeal_eq I ⟨O, hO⟩ x hxO, ← Ideal.map_pow] at ha
  have hle : (I.ideal ⟨O, hO⟩ ^ j).map (anGermHom O x hxO) ≤
      ((LinearMap.toSpanSingleton ((analyticSpace X).presheaf.stalk x) _
        (unitGerm (toScheme X) (Y := X.toLocallyRingedSpace) N s x hx)).ker :
          Ideal ((analyticSpace X).presheaf.stalk x)) := by
    refine Ideal.map_le_iff_le_comap.mpr fun c hc ↦ ?_
    have h₄ : c • s' = 0 := LinearMap.mem_ker.mp (h₃ hc)
    refine LinearMap.mem_ker.mpr ?_
    have h₅ := unitGerm_smul (toScheme X) (Y := X.toLocallyRingedSpace) N (V := O) c s' x hxO
    have h₆ := unitGerm_map (toScheme X) (Y := X.toLocallyRingedSpace) N (homOfLE hOV') s x hxO
    have h₇ : unitGerm (toScheme X) (Y := X.toLocallyRingedSpace) N (c • s') x hxO = 0 := by
      rw [h₄]
      exact unitGerm_zero (toScheme X) (Y := X.toLocallyRingedSpace) N (V := O) x hxO
    refine Eq.trans ?_ (h₅.symm.trans h₇)
    exact congrArg (fun z ↦ anGerm c x hxO • z) h₆.symm
  exact LinearMap.mem_ker.mp (hle ha)

end Sections

variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [IsProper (X ↘ Spec (.of ℂ))]
  {I : X.IdealSheafData} {k : ℕ} (g : idealPow I k ⟶ structureModule X)

/-- The function `f - c` on `U`, where `f` is the function defined by `g : I^k → 𝒪_X`. -/
def subFun (c : ℂ) : Γ(X, (I.support.compl : X.Opens)) := poleValue I (subCst g c)

omit [IsProper (X ↘ Spec (.of ℂ))] in
/-- `(f - c) s = f s - c s`. -/
lemma subFun_smul (c : ℂ) (N : X.Modules) (s : Γ(N, (I.support.compl : X.Opens))) :
    subFun g c • s = (show Γ(X, (I.support.compl : X.Opens)) from poleValue I g) • s -
      (cst c N).app (I.support.compl : X.Opens) s := by
  let κ : Γ(X, (I.support.compl : X.Opens)) :=
    X.presheaf.map (homOfLE (le_top : (I.support.compl : X.Opens) ≤ ⊤)).op (constHom X c)
  have h₁ : subFun g c = (show Γ(X, (I.support.compl : X.Opens)) from poleValue I g) - κ := by
    have h₂ : (show Γ(X, (I.support.compl : X.Opens)) from
        poleValue I (powι I k ≫ cst c (structureModule X))) = κ * 1 := rfl
    rw [mul_one] at h₂
    rw [← h₂]
    rfl
  rw [h₁, sub_smul]
  rfl

/-- A coherent module whose analytification is killed by `f - c`: there `f s = c s`. -/
lemma smul_eq_cst_of_killedBy (c : ℂ) {N : X.Modules} {𝓝 : (analyticSpace X).Modules}
    (e : (analytification X).obj N ≅ 𝓝) (h : KilledBy (subCst g c) 𝓝)
    (s : Γ(N, (I.support.compl : X.Opens))) :
    (show Γ(X, (I.support.compl : X.Opens)) from poleValue I g) • s =
      (cst c N).app (I.support.compl : X.Opens) s := by
  have hk : Kills (subFun g c) 𝓝 := h (I.support.compl : X.Opens) (oneSection I k)
  have h₀ := smul_eq_zero_of_kills N (subFun g c) (hk.of_iso e) s
  rw [subFun_smul, sub_eq_zero] at h₀
  exact h₀

/-- **The map `(m, m') ↦ m' - c m` is injective** for all `c` such that `f` does not have the
eigenvalue `c` on maps from powers of `I` to `𝓕`. -/
theorem mono_pairsMap (hX : AllAlgebraicOnClosed X) (hU : IsAffineOpen (I.support.compl : X.Opens))
    (𝓕 : (analyticSpace X).Modules) [𝓕.IsFinitePresentation] (h𝓕 : IsTorsionFree I 𝓕) (c : ℂ)
    (hc : subFun g c ≠ 0)
    (hD : ∀ (n : ℕ) (ψ : (analytification X).obj (idealPow I n) ⟶ 𝓕),
      (∃ (m : ℕ) (h : n ≤ m) (σ : idealPow I m ⟶ idealPow I n), IsMulBy (poleValue I g) σ ∧
        (analytification X).map σ ≫ ψ =
          (analytification X).map (idealPowMap I h) ≫ ψ ≫ smulEnd 𝓕 (anConstHom X c)) →
      ∃ (m : ℕ) (h : n ≤ m), (analytification X).map (idealPowMap I h) ≫ ψ = 0) :
    Mono (pairsMap g 𝓕 c) := by
  have : IsNoetherian X := isNoetherian_of_isProper
  have := isFinitePresentation_pairs g 𝓕
  have hfst := mono_pairsFst g h𝓕
  have hcoh := isCoherent_idealPow I k
  have hw : subCst g c ≠ 0 := fun h ↦ hc (by rw [subFun, h]; rfl)
  have hkf : (kernel (pairsMap g 𝓕 c)).IsFinitePresentation := isFinitePresentation_kernel _
  have hkill := killedBy_kernel_pairsMap g h𝓕 c
  obtain ⟨N, hN, ⟨e⟩⟩ := isAlgebraic_of_killedBy hX (subCst g c) hw _ hkill
  have hNq : N.IsQuasicoherent := hN.isQuasicoherent
  let j : (analytification X).obj N ⟶ 𝓕 :=
    e.hom ≫ kernel.ι (pairsMap g 𝓕 c) ≫ pairsFst g 𝓕
  have hj : Mono j := mono_comp _ _
  -- `N` has no sections over `U`
  have hN0 : ∀ s : Γ(N, (I.support.compl : X.Opens)), s = 0 := by
    intro s
    obtain ⟨n, -, φ, hφ⟩ := exists_hom_idealPow (I := I) N s 0
    obtain ⟨m, hm, σ, hσ⟩ := exists_isMulBy (I := I) (poleValue I g) n n
    have hval : poleValue I (σ ≫ φ) = poleValue I (idealPowMap I hm ≫ φ ≫ cst c N) := by
      rw [poleValue_comp_of_isMulBy hσ, poleValue_idealPowMap_comp, poleValue_comp, hφ]
      exact smul_eq_cst_of_killedBy g c e hkill s
    obtain ⟨m', hm', e'⟩ := exists_idealPowMap_comp_eq (I := I) (F := N) _ _ hval
    obtain ⟨l, hl, h0⟩ := hD n ((analytification X).map φ ≫ j)
      ⟨m', hm.trans hm', idealPowMap I hm' ≫ σ, hσ.idealPowMap_comp hm', by
        have h₁ : (idealPowMap I hm' ≫ σ) ≫ φ = idealPowMap I (hm.trans hm') ≫ φ ≫ cst c N := by
          rw [Category.assoc, e', ← Category.assoc, idealPowMap_comp]
        rw [← Category.assoc, ← Functor.map_comp, h₁, Functor.map_comp, Functor.map_comp,
          analytification_map_cst, Category.assoc, Category.assoc, Category.assoc, comp_smulEnd]⟩
    have h₂ : (analytification X).map (idealPowMap I hl ≫ φ) = 0 := by
      rw [← cancel_mono j, zero_comp, Functor.map_comp, Category.assoc, h0]
    have hcl := isCoherent_idealPow I l
    have h₃ : idealPowMap I hl ≫ φ = 0 :=
      (bijective_analytification_map_of_isProper X (idealPow I l) N).1
        (h₂.trans ((analytification X).map_zero _ _).symm)
    rw [← hφ, ← poleValue_idealPowMap_comp hl φ, h₃]
    rfl
  -- so `N^an` is zero, as `𝓕` has no torsion
  have hb0 : ∀ (x : analyticSpace X) (b : ((analytification X).obj N).presheaf.stalk x), b = 0 := by
    intro x b
    have hb : b ∈ Submodule.span ((analyticSpace X).presheaf.stalk x) _ :=
      (span_unitGerm (toScheme X) (Y := X.toLocallyRingedSpace) N x).ge Submodule.mem_top
    induction hb using Submodule.span_induction with
    | zero => rfl
    | add a b _ _ ha hb => rw [ha, hb, add_zero]
    | smul r b _ hb => rw [hb, smul_zero]
    | mem b hb =>
      obtain ⟨V, hx, s, rfl⟩ := hb
      obtain ⟨l, hl⟩ := exists_pow_smul_unitGerm I hU N hN0 (V := V) s x hx
      apply injective_stalkMap_of_mono j x
      rw [map_zero]
      exact h𝓕.eq_zero l x _ fun a ha ↦ by rw [← _root_.map_smul, hl a ha, map_zero]
  refine (mono_iff_stalkFunctor_map_mono _).mpr fun x ↦ (ModuleCat.mono_iff_injective _).mpr
    ((injective_iff_map_eq_zero _).mpr fun μ hμ ↦ ?_)
  obtain ⟨ν, rfl⟩ := exists_kernel_ι_stalkMap_eq (pairsMap g 𝓕 c) x μ hμ
  obtain ⟨b, rfl⟩ := surjective_stalkMap_of_epi e.hom x ν
  rw [hb0 x b, map_zero, map_zero]

end AnalyticGluing

end SGA.SGA1.ExposeXII
